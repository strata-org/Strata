/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicit
public import Strata.Languages.Cortex.LangDefProps
public import Strata.DL.Imperative.Logic.TraceRelations
public import Strata.Languages.Cortex.SafeRefsProps
public import Strata.Languages.Cortex.SemanticsProps
import all Strata.Languages.Cortex.Module
import all Strata.DL.Lambda.LExpr
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.HeapExplicit
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryWF
import all Strata.DL.Lambda.Denote.LExprAnnotated
import all Init.Data.String.TakeDrop
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import Strata.Util.ExceptProps
import Strata.Languages.Cortex.HeapProps
import all Strata.DL.Lambda.Denote.LExprDenoteCompute
import Strata.Util.RelationsProps

/-! # Properties of the heap made explicit

`HeapExplicit.run` turns a program whose heap is the relation's state component into one
whose heap is the global `$heap`. This file states the relations of the pass's correctness
theorem (`heapExplicit_overapproximates`, in `HeapExplicitCorrect`) and proves the properties
of the pass and of its lowered commands that its proof composes:

- the output's trace is the input's, up to the assumptions the contract of `Heap.new` inserts
  at each allocation, which hold on the run that allocates the input's reference, the
  assumptions at the entry of the entry frame that its reference inputs are null or
  allocated, which `CortexInitEnvWF` gives, and up to the constraint assertions the output's
  writes get where the input's heap commands get none (`heapTraceRel`);
- the output starts from the input's initial environment with the heap the input starts from
  in `$heap` (`heapRin`); its states simulate the input's (`StateRel`).

## Key results

- `heapTraceRel`, `heapRin`, `heapRinSafe`, `SafeEntry`, `lowerFrame`, `lowerEntry`,
  `FrameFresh`, `FramePre`, `EntryFresh`, `EntryPre`, `StateRel`: the relations of the
  correctness theorem and of its simulation.
- `safeStart_of`: a run from an environment of `heapRinSafe` starts safe (`SafeStart`).
- `writeField_lowered`, `readField_lowered`: a lowered field write and read evaluate the
  relation's terms.
- `evalCmdE_offHeap`: a base command runs the same way in stores that agree off the heap's
  names.
- `write_runs`, `read_runs`: the assignments of a lowered field write and read run, from a
  store that agrees with the source's off the heap's names, to one that agrees with the
  source's after the access.
- `allocated_isRef`, `write_isHeap`: the sorts of the relation's heap terms' arguments and
  values.
- `ofTy_ground`, `eval_writeT_api`: a value of a ground type is an element of its sort, and a
  write term over expressions evaluates as the relation's write term over the values of those
  expressions.
- `HTrace`, `heapTraceRel_of_HTrace`, `HTrace.append`: the trace relation event by event.
- `eval_readAllocated`: the lowered assumption of a read has the value of the relation's.
- `eval_notT`, `eval_orT`, `eval_impliesT`: Core's typed negation, disjunction and implication
  evaluate as Boolean negation, disjunction and implication in a lawful heap API model.
- `lowerBody_ok`, `lowerCmd_writeField`, `lowerCmd_readField`, `lowerCmd_new`,
  `lowerCmd_readElem`, `lowerCmd_writeElem`, `lowerCmd_arrayLength`, `lowerCmd_newArray`: the
  shape of a lowered body and of each lowered heap command and array command.
- `RunsNormally`, `RunsNormally.steps`, `RunsNormally.append`: commands that each end normally
  step a block across them.
- `run_not_declares`, `run_eraseMono_heapTy`, `run_eraseMono_locsTy`: the pass refuses a program
  that declares a name of the heap API, so the erasure keeps the sorts `Heap` and `Locs`.
- `run_ok`, `run_erase`: the shape of the output, and the erasure of types and expressions,
  which the pass keeps.
- `run_erasureStable`, `run_eraseMono_refTy`, `run_eraseMono_tagTy`, `run_eraseMono_bool`,
  `run_eraseMono_int`, `run_eraseMono_field`, `run_eraseMono_elem`, `eraseExpr_writeT`,
  `eraseExpr_readT`: the erasure keeps `Ref`, `Tag`, `bool`, `int`, the erased field types, the
  element types of the arrays, and so the lowered heap terms.
- `writeField_simulates`, `readField_simulates`, `base_simulates`: a field write, a field read
  and a base command of the input are simulated by their lowered commands in the output, with
  the constraint checks the relation runs after them.
- `checkedCmd_cast_read`, `procVars_lowered`: the checks after a lowered read are the input's,
  and a lowered body has its input's constrained variables off the heap's names.
- `checkedCmd_base`, `exitChecks_lowered`, `entryChecks_lowered`: the output runs the input's
  constraint checks after a base command, at a normal return and at a call's entry.
- `run_heapNewClean`: the pass accepts only a program without a constrained type `Ref` or
  `Tag` and without a global `old h`, so a call of `Heap.new` checks no constraint and passes no
  global.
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
closed. A value is safe when every reference it holds, nested ones in datatype values included,
is `Ref.null` or allocated (`SafeRef`). The store's safety covers the globals; the output's global
initialization assumes it of each reference global it gives an arbitrary value (`heapInit`).
No premise requires the program to pass the reference check `UnorderedProgram.safeOps`, so for a
program that the check refuses, the guarantee of `heapExplicit_overapproximates` stops at the
program's first unsafe write, because the relation has no step for that write: in
`x := Obj(5, Box$Tag); assert false`, if `Obj(5, Box$Tag)` is not allocated, no run of the input
reaches the `assert`. -/
@[expose] def SafeEntry (Γ : UnorderedProgram) (ρ : Imperative.Env Core.Expression) : Prop :=
  (∀ x v, x ≠ entryHeapVar → ρ.store x = some v →
    SafeRef ρ.factory (entryHeap ρ.factory ρ.store) v) ∧
  HeapClosed (Program.unordered Γ).ctx ρ.factory (entryHeap ρ.factory ρ.store)

/-- The initial environments of the pass's theorem: related by `heapRin`, the input's starting
safe (`SafeEntry`). -/
@[expose] def heapRinSafe (Γ : UnorderedProgram) (ρ ρ' : Imperative.Env Core.Expression) : Prop :=
  heapRin ρ ρ' ∧ SafeEntry Γ ρ

/-- The procedure of `Γ` that the entry frame names, if its inputs are the frame's. -/
@[expose] noncomputable def frameProc (Γ : UnorderedProgram) (fr : Frame) : Option Procedure :=
  open Classical in
  (Γ.findProcedure? fr.proc).filter fun p => decide (p.inputs.map Prod.fst = fr.inputs)

/-- The reference inputs of the procedure of `Γ` that the entry frame names, with its inputs,
which the lowered entry frame assumes null or allocated, as the pass's lowering of an entry
procedure's body does; none for a frame that names no such procedure. -/
@[expose] noncomputable def frameRefInputs (Γ : UnorderedProgram) (fr : Frame) :
    List Core.Expression.Ident :=
  ((frameProc Γ fr).map (refInputs Γ)).getD []

/-- The parameters of a reference type of the procedure of `Γ` that the entry frame names,
with its inputs; none for a frame that names no such procedure. -/
@[expose] noncomputable def frameRefParams (Γ : UnorderedProgram) (fr : Frame) :
    List Core.Expression.Ident :=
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

/-- The entry's frame names no variable with the prefix `$heap` (`FrameFresh`), and its
postconditions read neither such a variable nor `old $heap`. -/
@[expose] def EntryFresh (e : Entry) : Prop :=
  FrameFresh e.frame ∧
  ∀ post ∈ e.ensures, ∀ x ∈ HasFvars.getFvars (P := Core.Expression) post.cond,
    ¬ pfx.isPrefixOf x.name ∧ x ≠ Core.CoreIdent.mkOld heapVar

/-- The entries of the pass's theorem: entries that name nothing with the prefix `$heap` and
whose postconditions read neither such a name nor `old $heap` (`EntryFresh`), and whose frame's
body is the body of the procedure of `Γ` it names. -/
@[expose] def EntryPre (Γ : UnorderedProgram) (e : Entry) : Prop :=
  EntryFresh e ∧ ∃ p, Γ.findProcedure? e.frame.proc = some p ∧ p.body = some e.frame.body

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
  ⟨hρ.2.1, hρ.2.2⟩

/-! ## The trace relation, event by event

`HTrace` relates the output's Core trace to the input's one event at a time; it implies the
pass's trace relation and composes along runs. -/

/-- The output's trace is the input's, event by event up to the store of each condition, with
assertions and true assumptions inserted. -/
inductive HTrace : Trace Core.Expression → Trace Core.Expression → Prop where
  | nil : HTrace [] []
  | keep {e e' t t'} : Event.SameValue (fun _ => True) e e' → HTrace t t' →
      HTrace (e :: t) (e' :: t')
  | assert {a t t'} : HTrace t t' → HTrace t (.assert a :: t')
  | assume {a t t'} :
      Core.Expression.eval a.factory a.store a.expr = some (HasBool.ttVal a.factory) →
      HTrace t t' → HTrace t (.assume a :: t')

/-- An event has the value of itself. -/
private theorem sameValue_refl (e : Event Core.Expression) : Event.SameValue (fun _ => True) e e := by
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
  | assert _ ih =>
    obtain ⟨t₁, h₁, h₂⟩ := ih
    exact ⟨t₁, h₁, .assert h₂⟩
  | assume ha _ ih =>
    obtain ⟨t₁, h₁, h₂⟩ := ih
    exact ⟨_, .assume trivial ha h₁, .keep (sameValue_refl _) h₂⟩

/-- `HTrace` composes along appended traces. -/
theorem HTrace.append {t₁ t₁' t₂ t₂' : Trace Core.Expression} (h₁ : HTrace t₁ t₁')
    (h₂ : HTrace t₂ t₂') : HTrace (t₁ ++ t₂) (t₁' ++ t₂') := by
  induction h₁ with
  | nil => exact h₂
  | keep he _ ih => exact .keep he ih
  | assert _ ih => exact .assert ih
  | assume ha _ ih => exact .assume ha ih

/-- A trace is related to itself. -/
private theorem HTrace.refl : ∀ t : Trace Core.Expression, HTrace t t
  | [] => .nil
  | e :: t => .keep (sameValue_refl e) (HTrace.refl t)

/-- Traces that `HTrace` relates are related by the pass's trace relation. -/
theorem heapTraceRel_of_HTrace {τ τ' : Trace Core.Expression}
    (h : HTrace τ τ') : heapTraceRel τ τ' :=
  h.inserts

/-! ## The lowered heap terms are the relation's

The relation states each heap step by an API term over the variables `$h`, `$o` and `$w`
(`apiEval`). A lowered read evaluates the same term over `$heap` and `$heap$obj`, and a lowered
write over `$heap`, `$heap$obj` and the value written. -/

/-- The renaming of the relation's API variables `$h` and `$o` to the variables `$heap` and
`$heap$obj` of the lowered commands. -/
@[expose] def apiRename : Core.Expression.Ident → Option Expr := fun x =>
  if x.name == "$h" then some (mkFvar heapVar) else if x.name == "$o" then some (mkFvar objVar)
  else none

/-- The read term over the lowered variables `$heap` and `$heap$obj` is the relation's read
term over its API variables `$h` and `$o`, with those variables renamed by `apiRename`. -/
private theorem readT_lowered (t : LMonoTy) (r : FieldRef) :
    readT t (mkFvar heapVar) (mkFvar objVar) (fieldConst r t) =
      (readT t (apiVar "$h") (apiVar "$o") (fieldConst r t)).substFvarsBy apiRename := (rfl)

/-- A term over the relation's API variables `$h` and `$o`, renamed, evaluates in a store whose
`$heap` and `$heap$obj` hold `h` and `o` as the term evaluates with `$h` and `$o` bound to
them. -/
private theorem eval_apiRename₂ {f : Fac} {σ : Store} {e : Expr} {h o : SemValue}
    (hfv : ∀ x ty, (x, ty) ∈ e.freeVars → x.name = "$h" ∨ x.name = "$o")
    (hh : σ (ident heapVar) = some h) (ho : σ (ident objVar) = some o) :
    Core.Expression.eval f σ (e.substFvarsBy apiRename) =
      apiEval f [("$h", h), ("$o", o)] e := by
  refine LExpr.denoteEval_substFvarsBy (T := Core.CoreLParams) (M := f) _ e
    (fun x ty r hx hl => .inl ?_) (fun x ty hx hl => ?_)
  · rcases hfv x ty hx with hn | hn <;>
      simp only [apiRename, hn, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, BEq.rfl,
        Option.some.injEq] at hl <;> subst hl <;> refine ⟨_, _, _, rfl, ?_⟩ <;>
      simp only [bindStore, hn, List.lookup] <;> first | exact hh | exact ho
  · rcases hfv x ty hx with hn | hn <;>
      simp only [apiRename, hn, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, BEq.rfl,
        reduceCtorEq] at hl

/-- The free variables of the relation's read term are `$h` and `$o`. -/
private theorem freeVars_readT (t : LMonoTy) (r : FieldRef) :
    ∀ x ty, (x, ty) ∈ (readT t (apiVar "$h") (apiVar "$o") (fieldConst r t)).freeVars →
      x.name = "$h" ∨ x.name = "$o" := by
  intro x ty hx
  simp only [readT, apiCall, mkApp, List.foldr_cons, List.foldr_nil, apiVar, mkFvar, fieldConst,
    List.foldl_cons, List.foldl_nil, LExpr.freeVars, List.nil_append, List.cons_append,
    List.append_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
  rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact .inl rfl
  · exact .inr rfl

/-- An allocated reference is a reference, in a heap. -/
theorem allocated_isRef {f : Fac} {h o : SemValue}
    (ha : apiHolds f [("$h", h), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o"))) :
    IsOfTy f o refTy ∧ IsOfTy f h heapTy := by
  obtain ⟨hd, τ, hty, -, -⟩ := (LExpr.denoteEval_eq_some_iff (T := Core.CoreLParams)).mp ha
  have htc := LExpr.HasTypeA_to_typeCheck hty
  have hvars : ∀ n, n = "$h" ∨ n = "$o" → (⟨n, ()⟩ : Core.Expression.Ident) ∈
      LExpr.LExpr.getVars (allocatedT (apiVar "$h") (apiVar "$o")) := by
    rintro n (rfl | rfl) <;> simp [allocatedT, apiCall, mkApp, apiVar, mkFvar, LExpr.LExpr.getVars]
  obtain ⟨vo, hvo, htco⟩ := hd ⟨"$o", ()⟩ (hvars _ (.inr rfl))
  obtain ⟨vh, hvh, htch⟩ := hd ⟨"$h", ()⟩ (hvars _ (.inl rfl))
  simp only [bindStore, List.lookup, String.reduceBEq, BEq.rfl, Option.some.injEq] at hvo hvh
  subst hvo hvh
  simp [allocatedT, apiCall, mkApp, apiVar, mkFvar, LExpr.annotateFvars, ValStore.ann, bindStore,
    List.lookup, LExpr.typeCheck] at htc
  by_cases h1 : LMonoTy.tcons "Heap" [] = h.sort.toMonoTy <;>
    by_cases h2 : LMonoTy.tcons "Ref" [] = o.sort.toMonoTy <;>
    simp [h1, h2, guard, LMonoTy.isArrow, refTy, heapTy, LMonoTy.arrow, failure] at htc
  exact ⟨⟨htco, by simp [LTy.toMonoType?, refTy, h2]⟩, ⟨htch, by simp [LTy.toMonoType?, heapTy, h1]⟩⟩

/-- A value that has a reference as an object (`CompositeRef`) is of sort `Composite`. -/
theorem compositeRef_isComposite {f : Fac} {v r : SemValue} (h : CompositeRef f v r) :
    IsOfTy f v compositeTy := by
  obtain ⟨hd, τ, hty, -, -⟩ := (LExpr.denoteEval_eq_some_iff (T := Core.CoreLParams)).mp h
  have htc := LExpr.HasTypeA_to_typeCheck hty
  obtain ⟨vo, hvo, htco⟩ := hd ⟨"$o", ()⟩
    (by simp [refOfCompositeT, apiCall, mkApp, apiVar, mkFvar, LExpr.LExpr.getVars])
  simp only [bindStore, List.lookup, BEq.rfl, Option.some.injEq] at hvo
  subst hvo
  simp [refOfCompositeT, apiCall, mkApp, apiVar, mkFvar, LExpr.annotateFvars, ValStore.ann,
    bindStore, List.lookup, LExpr.typeCheck] at htc
  by_cases h2 : LMonoTy.tcons "Composite" [] = v.sort.toMonoTy <;>
    simp [h2, guard, compositeTy, refTy, failure] at htc
  exact ⟨htco, by simp [LTy.toMonoType?, compositeTy, h2]⟩

/-- The reference a value of sort `Ref` denotes (`RefOf`) is itself. -/
theorem refOf_ref {f : Fac} {v r : SemValue} (h : RefOf f v r) (hv : IsOfTy f v refTy) :
    r = v := by
  rcases h with h | ⟨-, rfl⟩
  · have ho := (compositeRef_isComposite h).2
    have hr := hv.2
    simp only [LTy.toMonoType?, Option.some.injEq] at ho hr
    exact absurd (hr.trans ho.symm) (by decide)
  · rfl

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

/-- A write term evaluates to the model's `Heap.write` on the values of its arguments, the
field constant's among them. -/
private theorem eval_writeT {f : Fac} {σ : Store} {t : LMonoTy} (ht : t.IsGround) (r : FieldRef)
    {H O E : Expr}
    {xh : SortDenote f.model.tcInterp (heapTy.substTyVars f.tyVarVal)}
    {xo : SortDenote f.model.tcInterp (refTy.substTyVars f.tyVarVal)}
    {xw : SortDenote f.model.tcInterp (t.substTyVars f.tyVarVal)}
    (hH : Core.Expression.eval f σ H = some ⟨_, _, xh⟩)
    (hO : Core.Expression.eval f σ O = some ⟨_, _, xo⟩)
    (hE : Core.Expression.eval f σ E = some ⟨_, _, xw⟩) :
    Core.Expression.eval f σ (writeT t H O (fieldConst r t) E) =
      some ⟨_, heapTy.substTyVars f.tyVarVal,
        (f.model.opInterp "Heap.write"
            ((heapTy.arrow (refTy.arrow ((fieldTy t).arrow (t.arrow heapTy)))).substTyVars
              f.tyVarVal) :
          SortDenote f.model.tcInterp (heapTy.substTyVars f.tyVarVal) →
          SortDenote f.model.tcInterp (refTy.substTyVars f.tyVarVal) →
          SortDenote f.model.tcInterp ((fieldTy t).substTyVars f.tyVarVal) →
          SortDenote f.model.tcInterp (t.substTyVars f.tyVarVal) →
          SortDenote f.model.tcInterp (heapTy.substTyVars f.tyVarVal)) xh xo
          (f.model.opInterp s!"{r.owner}.{r.field}" ((fieldTy t).substTyVars f.tyVarVal)) xw⟩ := by
  letI := f.model.allInhabited
  obtain ⟨hdH, tH, rfl⟩ := (LExpr.denoteEval_eq_mk_iff (M := f) (τ := heapTy) rfl).mp hH
  obtain ⟨hdO, tO, rfl⟩ := (LExpr.denoteEval_eq_mk_iff (M := f) (τ := refTy) rfl).mp hO
  obtain ⟨hdE, tE, rfl⟩ := (LExpr.denoteEval_eq_mk_iff (M := f) (τ := t) ht).mp hE
  refine (LExpr.denoteEval_eq_mk_iff (M := f) (τ := heapTy) rfl).mpr ⟨fun x hx => ?_, ?_, ?_⟩
  · simp only [writeT, apiCall, mkApp, List.foldr_cons, List.foldr_nil, fieldConst,
      List.foldl_cons, List.foldl_nil, LExpr.LExpr.getVars, List.nil_append, List.append_nil,
      List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hdH x hx
    · exact hdO x hx
    · exact hdE x hx
  · exact .app (.app (.app (.app .op tH) tO) .op) tE
  · have h1 := LExpr.HasTypeA.app (m := Core.coreLoc) (.op (m := Core.coreLoc)
      (o := ⟨"Heap.write", ()⟩)
      (ty := [heapTy, refTy, fieldTy t, t].foldr LMonoTy.arrow heapTy)) tH
    have h2 := LExpr.HasTypeA.app (m := Core.coreLoc) h1 tO
    have h3 := LExpr.HasTypeA.app (m := Core.coreLoc) h2
      (.op (m := Core.coreLoc) (o := ⟨s!"{r.owner}.{r.field}", ()⟩) (ty := fieldTy t))
    exact denote_eq_of_Denotes (.app .nil (h_fn := h3) (.app .nil (h_fn := h2) (.app .nil
      (h_fn := h1) (.app .nil (h_fn := .op) (.op .nil) (denote_Denotes _ _ _ _ _ _ _ tH))
      (denote_Denotes _ _ _ _ _ _ _ tO)) (h_arg := .op) (.op .nil))
      (denote_Denotes _ _ _ _ _ _ _ tE)) rfl

/-- A write term over expressions whose values are a heap `h`, a reference `o` and a value `w`
of the field's type evaluates as the relation's write term over its API variables bound to
`h`, `o` and `w`. -/
theorem eval_writeT_api {f : Fac} {σ : Store} {t : LMonoTy} {r : FieldRef} {H O E : Expr}
    {h o w : SemValue} (hh : IsOfTy f h heapTy) (ho : IsOfTy f o refTy) (hw : IsOfTy f w t)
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

/-- The receiver `o` of a field access evaluates, in the store `σ`, only to a reference, of the
sort `Ref`, not to an object of the sort `Composite`: the output's `$heap$obj := o` keeps the sort
`Ref` of `$heap$obj`, so it runs only on such a receiver. -/
@[expose] def RecvRef (Γ : UnorderedProgram) (f : Fac) (σ : Store) (o : Expr) : Prop :=
  ∀ v, ceval Γ f σ o = some v → IsOfTy f v refTy

/-- The receiver of the field or array access `c`, if it is one, evaluates in the store `σ` only to
a reference (`RecvRef`). -/
@[expose] def CmdRecvRef (Γ : UnorderedProgram) (f : Fac) (σ : Store) : IRCmd → Prop
  | .readField _ o _ _ | .writeField o _ _ _ => RecvRef Γ f σ o
  | .readElem _ a _ _ _ | .writeElem a _ _ _ _ | .arrayLength _ a _ => RecvRef Γ f σ a
  | _ => True

/-- No field of `Γ` has a type that erases to `Composite`: the output's read of a field assumes only
the facts of a field of type `Ref`. -/
@[expose] def FieldsNoComposite (Γ : UnorderedProgram) : Prop :=
  ∀ r d, Γ.findField? r = some d → fieldMonoTy Γ d ≠ compositeTy

/-- A source field write is the lowered `$heap := Heap.write($heap, $heap$obj, C.f, e)`: in a
store whose `$heap` and `$heap$obj` hold the source heap and the receiver, and in which an
expression `E` evaluates to the value written, the lowered term over `E` evaluates to the
source heap after the write, and the write keeps the environment, ends normally and emits
nothing. -/
theorem writeField_lowered {Γ : UnorderedProgram} {s s' : CState} {obj rhs : Expr}
    {r : FieldRef} {md : MD} {evs : Trace Core.Expression}
    (h : EvalIRCmd Γ s (.writeField obj r rhs md) s' evs)
    (hrecv : RecvRef Γ s.env.factory s.env.store obj) :
    ∃ v w d, ceval Γ s.env.factory s.env.store obj = some v ∧
      ceval Γ s.env.factory s.env.store rhs = some w ∧ Γ.findField? r = some d ∧
      IsOfTy s.env.factory w (fieldMonoTy Γ d) ∧ s'.env = s.env ∧ s'.exn = s.exn ∧ evs = [] ∧
      ∀ (σ : Store) (E : Expr), σ (ident heapVar) = some s.heap → σ (ident objVar) = some v →
        Core.Expression.eval s.env.factory σ E = some w →
        Core.Expression.eval s.env.factory σ
          (writeT (fieldMonoTy Γ d) (mkFvar heapVar) (mkFvar objVar)
            (fieldConst r (fieldMonoTy Γ d)) E) = some s'.heap := by
  cases h with
  | writeField hv hro ha hw _ hd hty hwr =>
    obtain rfl := refOf_ref hro (hrecv _ hv)
    obtain ⟨hvr, hht⟩ := allocated_isRef ha
    exact ⟨_, _, _, hv, hw, hd, hty, rfl, rfl, rfl, fun σ E hh ho hE =>
      (eval_writeT_api hht hvr hty (LExpr.denoteEval_fvar hh hht.1)
        (LExpr.denoteEval_fvar ho hvr.1) hE).trans hwr⟩

/-- A source field read is the lowered `x := Heap.read($heap, $heap$obj, C.f)`: in a store
whose `$heap` and `$heap$obj` hold the source heap and the receiver, the lowered term
evaluates to the value the source reads, which has the type of `x`'s value; the source keeps
its heap and emits the read's assumptions (`readEvents`). -/
theorem readField_lowered {Γ : UnorderedProgram} {s s' : CState} {x : Core.Expression.Ident}
    {obj : Expr} {r : FieldRef} {md : MD} {evs : Trace Core.Expression}
    (h : EvalIRCmd Γ s (.readField x obj r md) s' evs)
    (hrecv : RecvRef Γ s.env.factory s.env.store obj) :
    ∃ v w d, ceval Γ s.env.factory s.env.store obj = some v ∧ Γ.findField? r = some d ∧
      HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x w ∧
      UpdateState Core.Expression s.env.store x w s'.env.store ∧ s'.heap = s.heap ∧
      s'.env.factory = s.env.factory ∧ s'.exn = s.exn ∧
      evs = readEvents Γ s.env.factory s.heap v r d md ∧
      ∀ σ : Store, σ (ident heapVar) = some s.heap → σ (ident objVar) = some v →
        Core.Expression.eval s.env.factory σ
          (readT (fieldMonoTy Γ d) (mkFvar heapVar) (mkFvar objVar)
            (fieldConst r (fieldMonoTy Γ d))) = some w := by
  cases h with
  | readField hv hro _ hd hrd hty hup =>
    obtain rfl := refOf_ref hro (hrecv _ hv)
    exact ⟨_, _, _, hv, hd, hty, hup, rfl, rfl, rfl, rfl, fun σ hh ho =>
      (readT_lowered _ r ▸ eval_apiRename₂ (freeVars_readT _ r) hh ho).trans hrd⟩

/-- The free variables of the assumption of a read are `$heap` and `$heap$obj`. -/
private theorem freeVars_readAllocatedT (Γ : UnorderedProgram) (r : FieldRef) :
    ∀ x ty, (x, ty) ∈ (eraseExpr Γ (readAllocatedT r)).freeVars →
      x = ident heapVar ∨ x = ident objVar := by
  intro x ty hx
  simp only [eraseExpr, LExpr.replaceUserProvidedType, readAllocatedT, nullOrAllocatedT, orT,
    WFLFunc.opExpr, LFunc.opExpr, LFuncDefined.opExpr, readT, allocatedT, apiCall, mkApp,
    List.foldr_cons, List.foldr_nil, mkFvar, fieldConst, nullRef, List.foldl_cons,
    List.foldl_nil, LExpr.freeVars, List.nil_append, List.cons_append, List.append_nil,
    List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
  rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [ident, heapVar, objVar]

/-- In a store whose `$heap` and `$heap$obj` hold the heap and the receiver, the lowered
assumption of a read has the value of the relation's (`readEvents`). -/
theorem eval_readAllocated {Γ : UnorderedProgram} {f : Fac} {σ : Store} {r : FieldRef}
    {h o : SemValue} (hh : σ (ident heapVar) = some h) (ho : σ (ident objVar) = some o) :
    Core.Expression.eval f σ (eraseExpr Γ (readAllocatedT r)) =
      Core.Expression.eval f (bindStore [(readHeapVar, h), (readObjVar, o)])
        (eraseExpr Γ (readAllocatedT r)) :=
  LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) _ fun x ty hx => by
    rcases freeVars_readAllocatedT Γ r x ty hx with rfl | rfl
    · rw [hh]; simp [bindStore, ident, heapVar, List.lookup]
    · rw [ho]; simp [bindStore, ident, objVar, readObjVar, readHeapVar, List.lookup]

/-- In a lawful heap API model, `!a` evaluates to the negation of the Boolean `a` evaluates
to. -/
theorem eval_notT {Γ : UnorderedProgram} {f : Fac} (hm : HeapApiModel Γ f) {σ : Store} {a : Expr}
    {x : Bool} (ha : Core.Expression.eval f σ a = some (SemValue.ofBool f.model.tcInterp x)) :
    Core.Expression.eval f σ (notT a) = some (SemValue.ofBool f.model.tcInterp (!x)) :=
  (LExpr.denoteEval_app_op_bool_iff (T := Core.CoreLParams) (M := f)
    (o := ⟨"Bool.Not", ()⟩)).mpr ⟨x, ha, (hm.boolNot x).symm⟩

/-- In a lawful heap API model, `a || b` evaluates to the disjunction of the Booleans `a` and
`b` evaluate to. -/
theorem eval_orT {Γ : UnorderedProgram} {f : Fac} (hm : HeapApiModel Γ f) {σ : Store}
    {a b : Expr} {x y : Bool}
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
    {a b : Expr} {x y : Bool}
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
    (rest : List IRCmd) (tr : TransferCmd Label Core.Expression) :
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

/-- The pass accepts only a program whose bodies' commands pass `heapCmdTyped`, `newInitsOff`,
and `newCanon`, and whose fields pass `fieldsNoComposite` (`inputError?`). -/
theorem run_inputError {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    inputError? Γ = none := by
  unfold run at hrun
  dsimp only at hrun
  repeat (split at hrun; · cases hrun)
  rename_i h
  revert h
  cases inputError? Γ <;> simp

/-- The pass accepts only a program whose erasure keeps `Ref`, `Tag`, `bool` and the erased type
of each field. -/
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

/-- The pass accepts only a program without a constrained type `Ref` or `Tag` and without a
global `old h`. -/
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

/-- The pass keeps the erasure of types and expressions. -/
theorem run_erase {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    eraseMono Γ' = eraseMono Γ ∧ eraseExpr Γ' = eraseExpr Γ ∧ eraseTy Γ' = eraseTy Γ := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  have hm : eraseMono Γ' = eraseMono Γ := by
    funext t
    simp only [eraseMono, hk, eraseRefs_congr hc]
  refine ⟨hm, ?_, ?_⟩ <;> funext x
  · unfold eraseExpr; rw [hm]
  · cases x; simp only [eraseTy, hm]

/-! ## The shape of the lowered bodies -/

/-- A lowered body: its blocks are the input's, each with its commands lowered, after a new
entry block. -/
theorem lowerBody_ok {Γ : UnorderedProgram} {refIns refPars : List Core.Expression.Ident}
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

/-- A lowered field write: the assignment of the receiver, the assertion of the constraint of
the field's declared type on the value, and the assignment of the heap. -/
theorem lowerCmd_writeField {Γ : UnorderedProgram} {rv : List String} {o e : Expr} {r : FieldRef} {md : MD}
    {cs : List IRCmd} (h : lowerCmd Γ rv (.writeField o r e md) = .ok cs) :
    ∃ d, Γ.findField? r = some d ∧ cs = [setTo objVar o md] ++
      (checkOf Γ true (mangle (fieldDeclTy d)) e md).map .cmd ++
      [setTo heapVar (writeT (fieldMonoTy Γ d) (mkFvar heapVar) (mkFvar objVar)
        (fieldConst r (fieldMonoTy Γ d)) e) md] := by
  simp only [lowerCmd] at h
  split at h
  · cases h; exact ⟨_, ‹_›, rfl⟩
  · cases h

/-- A lowered field read: the assignment of the receiver, the assumption of a field of a
reference type, and the cast of the
value read to the field's declared type. -/
theorem lowerCmd_readField {Γ : UnorderedProgram} {rv : List String} {x : Core.Expression.Ident} {o : Expr}
    {r : FieldRef} {md : MD} {cs : List IRCmd}
    (h : lowerCmd Γ rv (.readField x o r md) = .ok cs) :
    ∃ d, Γ.findField? r = some d ∧ cs = [setTo objVar o md] ++
      (if fieldMonoTy Γ d = refTy then [.cmd (.assume "allocated" (readAllocatedT r) md)]
        else []) ++
      [.cast x (mangle (fieldDeclTy d)) (readT (fieldMonoTy Γ d) (mkFvar heapVar) (mkFvar objVar)
        (fieldConst r (fieldMonoTy Γ d))) .assume md] := by
  simp only [lowerCmd] at h
  split at h
  · cases h; exact ⟨_, ‹_›, rfl⟩
  · cases h

/-- A lowered allocation: the call of `Heap.new` on `$heap`, and the new reference copied to
`$heap$obj` followed by the writes of the fields the `new` lists (`listedFields`) with their
initializers (`writeCmds`). -/
theorem lowerCmd_new {Γ : UnorderedProgram} {rv : List String} {x : Core.Expression.Ident}
    {c : TypeName} {inits : List (FieldRef × Expr)} {md : MD} {cs : List IRCmd}
    (h : lowerCmd Γ rv (.new x c inits md) = .ok cs) :
    ∃ wss, List.Rel₂ (fun (rd : FieldRef × FieldDecl) ws => ∃ e,
        inits.lookup rd.1 = some e ∧ ws = writeCmds Γ rd.1 rd.2 e md) (listedFields Γ c inits) wss ∧
      cs = .call [ident heapVar, x] heapNewName [mkFvar heapVar, tagConst c] md ::
        setTo objVar (mkFvar x.name) md :: wss.flatten := by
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

/-- A base command is kept, followed by the assumption that a reference it chooses is `Ref.null` or
allocated. -/
theorem lowerCmd_cmd (Γ : UnorderedProgram) (rv : List String) (c : Cmd Core.Expression) :
    lowerCmd Γ rv (.cmd c) = .ok (.cmd c :: nondetAssume Γ rv c) := (rfl)

/-- A call is kept. -/
theorem lowerCmd_call (Γ : UnorderedProgram) (rv : List String)
    (lhs : List Core.Expression.Ident) (q : ProcName) (args : List Expr) (md : MD) :
    lowerCmd Γ rv (.call lhs q args md) = .ok [.call lhs q args md] := (rfl)

/-- A lowered element read: the assignments of the array and of the index around the assumption
that names the element type, the bounds check, the assumption of an element of a reference type,
and the cast of the element read. -/
theorem lowerCmd_readElem {Γ : UnorderedProgram} {rv : List String} {x : Core.Expression.Ident}
    {a i : Expr} {ety : Core.Expression.Ty} {md : MD} {cs : List IRCmd}
    (h : lowerCmd Γ rv (.readElem x a i ety md) = .ok cs) :
    ∃ m, ety = .forAll [] m ∧ cs = [setTo objVar a md,
      .cmd (.assume (elemLabel m) trueT md), setTo idxVar i md,
      .cmd (.assert "index-out-of-range" inBoundsT md)] ++
      (if eraseMono Γ m = refTy then [.cmd (.assume "allocated" (nullOrAllocatedT (mkFvar heapVar)
        (elemAtT (eraseMono Γ m) (mkFvar heapVar) (mkFvar objVar) (mkFvar idxVar))) md)]
        else []) ++
      [.cast x (mangle m) (elemAtT (eraseMono Γ m) (mkFvar heapVar) (mkFvar objVar)
        (mkFvar idxVar)) .assume md] := by
  obtain ⟨vs, m⟩ := ety
  cases vs with
  | nil => simp only [lowerCmd, Except.ok.injEq] at h; exact ⟨m, rfl, h.symm⟩
  | cons => cases h

/-- A lowered element write: the assignments of the array and of the index around the
assumption that names the element type, the bounds check, the assignment of the value, its
constraint checks, and the write. -/
theorem lowerCmd_writeElem {Γ : UnorderedProgram} {rv : List String} {a i v : Expr}
    {ety : Core.Expression.Ty} {md : MD} {cs : List IRCmd}
    (h : lowerCmd Γ rv (.writeElem a i v ety md) = .ok cs) :
    ∃ m, ety = .forAll [] m ∧ valTyOk Γ (eraseMono Γ m) = true ∧
      cs = [setTo objVar a md,
      .cmd (.assume (elemLabel m) trueT md), setTo idxVar i md,
      .cmd (.assert "index-out-of-range" inBoundsT md), setTo elemValVar v md] ++
      (checkOf Γ true (mangle m) (mkFvar elemValVar) md).map .cmd ++
      [setTo heapVar (elemPutT (eraseMono Γ m) (mkFvar heapVar) (mkFvar objVar)
        (mkFvar idxVar) (mkFvar elemValVar)) md] := by
  obtain ⟨vs, m⟩ := ety
  cases vs with
  | nil =>
    simp only [lowerCmd] at h
    split at h
    · cases h
    · rename_i hv
      simp only [Except.ok.injEq] at h
      exact ⟨m, rfl, by simpa using hv, h.symm⟩
  | cons => cases h

/-- A lowered length read: the assignment of the array and the write of its length. -/
theorem lowerCmd_arrayLength {Γ : UnorderedProgram} {rv : List String}
    {x : Core.Expression.Ident} {a : Expr} {md : MD} {cs : List IRCmd}
    (h : lowerCmd Γ rv (.arrayLength x a md) = .ok cs) :
    cs = [setTo objVar a md, .cmd (.set x (.det (lengthT (mkFvar objVar))) md)] := by
  simp only [lowerCmd, Except.ok.injEq] at h; exact h.symm

/-- A lowered array allocation: the assignment of the length, its check, the call of `Heap.new`
on `$heap` with the tag of the arrays of the element type, and the assumptions of the length and
of closedness. -/
theorem lowerCmd_newArray {Γ : UnorderedProgram} {rv : List String} {x : Core.Expression.Ident}
    {ety : Core.Expression.Ty} {n : Expr} {md : MD} {cs : List IRCmd}
    (h : lowerCmd Γ rv (.newArray x ety n md) = .ok cs) :
    ∃ m, ety = .forAll [] m ∧ cs = [setTo lenVar n md,
      .cmd (.assert "negative-array-length" nonNegT md),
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

/-- The writes of a field mention no array type. -/
private theorem writeCmds_arrayTys (Γ : UnorderedProgram) (r : FieldRef) (d : FieldDecl) (e : Expr)
    (md : MD) : (writeCmds Γ r d e md).flatMap cmdArrayTys = [] := by
  simp only [writeCmds, List.flatMap_append, checkOf_arrayTys]
  rfl

/-- The lowered commands mention only array types that the input's command mentions. -/
theorem lowerCmd_arrayTys {Γ : UnorderedProgram} {rv : List String} {c : IRCmd}
    {cs : List IRCmd} (h : lowerCmd Γ rv c = .ok cs) :
    cs.flatMap cmdArrayTys ⊆ cmdArrayTys c := by
  cases c with
  | readField x o r md =>
    obtain ⟨d, -, rfl⟩ := lowerCmd_readField h
    split <;> exact List.Subset.refl _
  | writeField o r e md =>
    obtain ⟨d, -, rfl⟩ := lowerCmd_writeField h
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, checkOf_arrayTys]
    exact List.nil_subset _
  | new x c inits md =>
    obtain ⟨wss, hr, rfl⟩ := lowerCmd_new h
    have hw : ∀ {l : List (FieldRef × FieldDecl)} {wss : List (List IRCmd)},
        List.Rel₂ (fun (rd : FieldRef × FieldDecl) ws => ∃ e,
          inits.lookup rd.1 = some e ∧ ws = writeCmds Γ rd.1 rd.2 e md) l wss →
        wss.flatten.flatMap cmdArrayTys = [] := by
      intro l wss hr
      induction hr with
      | nil => rfl
      | cons hd _ ih =>
        obtain ⟨e, -, rfl⟩ := hd
        rw [List.flatten_cons, List.flatMap_append, writeCmds_arrayTys, ih]
        rfl
    simp only [List.flatMap_cons, hw hr]
    exact List.nil_subset _
  | cmd b =>
    cases b with
    | init x ty e md =>
      cases e with
      | det => cases h; simp [nondetAssume, cmdArrayTys]
      | nondet =>
        cases h
        simp only [nondetAssume]
        split <;> simp [cmdArrayTys, assumeSafe, baseArrayTys]
    | set x e md =>
      cases h
      cases e <;> simp only [nondetAssume] <;> (try split) <;>
        simp [cmdArrayTys, assumeSafe, baseArrayTys]
    | _ => cases h; simp [nondetAssume, cmdArrayTys]
  | readElem x a i ety md =>
    obtain ⟨m, rfl, rfl⟩ := lowerCmd_readElem h
    split <;> simp [cmdArrayTys, setTo, baseArrayTys, trueT]
  | writeElem a i v ety md =>
    obtain ⟨m, rfl, -, rfl⟩ := lowerCmd_writeElem h
    simp only [List.flatMap_append, checkOf_arrayTys]
    simp [cmdArrayTys, setTo, baseArrayTys, trueT]
  | arrayLength x a md =>
    rw [lowerCmd_arrayLength h]
    simp [cmdArrayTys, setTo, baseArrayTys]
  | newArray x ety n md =>
    obtain ⟨m, rfl, rfl⟩ := lowerCmd_newArray h
    simp [cmdArrayTys, setTo, baseArrayTys]
  | instanceOfComponent => cases h
  | _ => cases h; simp

/-- Each temporary of a lowered command: the receiver, an index, a length, or the value of an
element write, at a type `valTyOk` accepts. -/
theorem temps_cases {Γ : UnorderedProgram} {c : IRCmd} {p : String × LMonoTy}
    (hp : p ∈ temps Γ c) : p = (objVar, refTy) ∨ p = (idxVar, .int) ∨ p = (lenVar, .int) ∨
      (p.1 = elemValVar ∧ valTyOk Γ p.2 = true) := by
  unfold temps at hp
  split at hp
  all_goals (try split at hp)
  all_goals (simp_all <;> grind)

/-- The temporary for the value written by a lowered command has the erased element type of an
element write. -/
theorem temps_val {Γ : UnorderedProgram} {c : IRCmd} {t : LMonoTy}
    (hp : (elemValVar, t) ∈ temps Γ c) :
    ∃ a i v vs m md, c = .writeElem a i v (.forAll vs m) md ∧ t = eraseMono Γ m := by
  unfold temps at hp
  split at hp
  all_goals (try split at hp)
  all_goals (simp_all [objVar, readObjVar, idxVar, lenVar, elemValVar] <;>
    first | grind | exact absurd hp.1 (by decide))

/-- The temporaries of a lowered command are of types that mention no array type. -/
private theorem temps_ty {Γ : UnorderedProgram} {c : IRCmd} :
    ∀ p ∈ temps Γ c, monoArrayTys p.2 = [] := by
  intro p hp
  rcases temps_cases hp with rfl | rfl | rfl | ⟨-, h⟩
  all_goals first
    | rfl
    | (simp only [valTyOk, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h; exact h.2)

/-- Lowered commands mention only array types that the input's commands mention. -/
private theorem flatten_arrayTys {Γ : UnorderedProgram} {rv : List String} :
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
theorem lowerBody_arrayTys {Γ : UnorderedProgram} {refIns refPars : List Core.Expression.Ident}
    {b b' : Body} (h : lowerBody Γ refIns refPars b = .ok b') :
    bodyArrayTys b' ⊆ bodyArrayTys b := by
  unfold lowerBody at h
  obtain ⟨blocks, hb, h⟩ := (Except.bind_is_ok _ _ _).mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hdecl : ∀ c ∈ (refIns.map fun x => assumeSafe x .empty) ++
      ((b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.flatMap (temps Γ)).eraseDups.map
        fun (x, t) => IRCmd.cmd (.init (ident x) (mono t) .nondet .empty)),
      cmdArrayTys c = [] := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc; rfl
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
    simp [procArrayTys, heapNew, tysArrayTys, mono, heapTy, tagTy, refTy, monoArrayTys,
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
    (arrayTys (Program.unordered Γ').ctx).isEmpty = (arrayTys (Program.unordered Γ).ctx).isEmpty := by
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

/-- The erasure keeps a write term over variables and a value `e` when it keeps `Heap`, `Ref`
and the field's type, and erases `e`. -/
theorem eraseExpr_writeT {Γ : UnorderedProgram} {t : LMonoTy}
    (hH : eraseMono Γ heapTy = heapTy) (hR : eraseMono Γ refTy = refTy) (ht : eraseMono Γ t = t)
    (r : FieldRef) (a b : String) (e : Expr) :
    eraseExpr Γ (writeT t (mkFvar a) (mkFvar b) (fieldConst r t) e) =
      writeT t (mkFvar a) (mkFvar b) (fieldConst r t) (eraseExpr Γ e) := by
  simp [eraseExpr, writeT, apiCall, mkApp, LExpr.replaceUserProvidedType, mkFvar, fieldConst,
    eraseMono_arrow, eraseMono_fieldTy ht, hR, hH, ht]

/-- The erasure keeps a read term over variables when it keeps `Heap`, `Ref` and the field's
type. -/
theorem eraseExpr_readT {Γ : UnorderedProgram} {t : LMonoTy}
    (hH : eraseMono Γ heapTy = heapTy) (hR : eraseMono Γ refTy = refTy) (ht : eraseMono Γ t = t)
    (r : FieldRef) (a b : String) :
    eraseExpr Γ (readT t (mkFvar a) (mkFvar b) (fieldConst r t)) =
      readT t (mkFvar a) (mkFvar b) (fieldConst r t) := by
  simp [eraseExpr, readT, apiCall, mkApp, LExpr.replaceUserProvidedType, mkFvar, fieldConst,
    eraseMono_arrow, eraseMono_fieldTy ht, hR, hH, ht]

/-- The erasure keeps `Ref` in a program the pass accepts. -/
theorem run_eraseMono_refTy {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    eraseMono Γ refTy = refTy := by
  have h := run_erasureStable hrun
  simp only [erasureStable, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.2

/-- The erasure keeps `int` in a program the pass accepts. -/
theorem run_eraseMono_int {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    eraseMono Γ .int = .int := by
  have h := run_erasureStable hrun
  simp only [erasureStable, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1

/-- The erasure keeps `Tag` in a program the pass accepts. -/
theorem run_eraseMono_tagTy {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    eraseMono Γ tagTy = tagTy := by
  have h := run_erasureStable hrun
  simp only [erasureStable, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

/-- The erasure keeps `bool` in a program the pass accepts. -/
theorem run_eraseMono_bool {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    eraseMono Γ .bool = .bool := by
  have h := run_erasureStable hrun
  simp only [erasureStable, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

/-- The erasure keeps the erased type of each field of a program the pass accepts. -/
theorem run_eraseMono_field {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {r : FieldRef} {d : FieldDecl} (hd : Γ.findField? r = some d) :
    eraseMono Γ (fieldMonoTy Γ d) = fieldMonoTy Γ d := by
  have h := run_erasureStable hrun
  simp only [erasureStable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  simp only [UnorderedProgram.findField?, Option.bind_eq_some_iff] at hd
  obtain ⟨c, hc, hd⟩ := hd
  exact h.1.2 c (List.mem_of_find?_eq_some hc) d (List.mem_of_find?_eq_some hd)

/-- The erasure keeps each erased element type of a program the pass accepts. -/
theorem run_eraseMono_elem {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {t : LMonoTy}
    (ht : t ∈ elemTys Γ) : eraseMono Γ t = t := by
  have h := run_erasureStable hrun
  simp only [erasureStable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact h.2 t ht

/-! ## Stores that agree off the heap's names

The output's stores are the input's with the names of the prefix `$heap` added. A command
that reads and writes no such name runs the same way in both. -/

/-- `σ'` agrees with `σ` on every name without the prefix `$heap`. -/
@[expose] def OffHeap (σ σ' : Store) : Prop := ∀ x : Core.Expression.Ident,
  ¬ pfx.isPrefixOf x.name → σ' x = σ x

/-- No free variable of `e` has the prefix `$heap`. -/
@[expose] def ExprOffHeap (e : Expr) : Prop :=
  ∀ x ty, (x, ty) ∈ e.freeVars → ¬ pfx.isPrefixOf x.name

/-- A base command names no variable with the prefix `$heap`. -/
@[expose] def CmdOffHeap : Cmd Core.Expression → Prop
  | .init x _ e _ | .set x e _ =>
    ¬ pfx.isPrefixOf x.name ∧ ∀ e', e = .det e' → ExprOffHeap e'
  | .assert _ e _ | .assume _ e _ | .cover _ e _ => ExprOffHeap e

/-- An expression without free variables of the prefix `$heap` has the same value in two
stores that agree off the heap's names. -/
private theorem eval_offHeap {f : Fac} {σ σ' : Store} {e : Expr} (he : ExprOffHeap e)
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
      .cons ⟨rfl, rfl, trivial, rfl, rfl, (eval_offHeap hc hσ)⟩ .nil⟩
  | eval_assume =>
    exact ⟨σ', _, .eval_assume, hσ, fun _ _ => rfl,
      .cons ⟨rfl, rfl, trivial, rfl, rfl, (eval_offHeap hc hσ)⟩ .nil⟩
  | eval_cover =>
    exact ⟨σ', _, .eval_cover, hσ, fun _ _ => rfl,
      .cons ⟨rfl, rfl, trivial, rfl, rfl, (eval_offHeap hc hσ)⟩ .nil⟩

/-! ## The lowered field accesses run

A lowered field access is a sequence of assignments over the temporaries. It runs in a store
that agrees with the source's off the heap's names, whose `$heap` holds the source heap and
whose temporaries hold values of their types, as the relation requires of an assignment. -/

/-- The receiver temporary of a field access is not the heap global. -/
private theorem objVar_ne_heapVar : ident objVar ≠ ident heapVar := fun h => by
  have := congrArg (fun x : Core.Expression.Ident => x.name.toList.take 6) h
  simp [ident, objVar, heapVar, readObjVar, readHeapVar] at this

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

/-- A name without the prefix `$heap` is no name built on that prefix. -/
private theorem ne_of_pfx {x : Core.Expression.Ident} (hx : ¬ pfx.isPrefixOf x.name) (s : String) :
    x ≠ ident (pfx ++ s) := by
  rintro rfl
  exact hx (pfx_isPrefixOf s)

/-- A name without the prefix `$heap` is not the heap global. -/
private theorem ne_heapVar {x : Core.Expression.Ident} (hx : ¬ pfx.isPrefixOf x.name) :
    x ≠ ident heapVar := ne_of_pfx hx ""
/-- A name without the prefix `$heap` is not the receiver temporary. -/
private theorem ne_objVar {x : Core.Expression.Ident} (hx : ¬ pfx.isPrefixOf x.name) :
    x ≠ ident objVar := ne_of_pfx hx "$obj"

/-- Setting `x` to the value `v` of `e`, whose type is the type of `x`'s current value. -/
private theorem set_runs {f : Fac} {σ : Store} {x : Core.Expression.Ident} {e : Expr} {v u : SemValue}
    {ty : Core.Expression.Ty} {md : MD} (hwf : WellFormedSemanticEvalVar (P := Core.Expression) f)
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
  simp only [writeT, apiCall, mkApp, List.foldr_cons, List.foldr_nil, apiVar, mkFvar, fieldConst,
    List.foldl_cons, List.foldl_nil, LExpr.annotateFvars, ValStore.ann, bindStore, List.lookup, BEq.rfl,
    Option.map_some, String.reduceBEq, LExpr.typeCheck, beq_iff_eq, Option.bind_eq_bind, Option.bind_some,
    LMonoTy.isArrow_arrow] at htc
  by_cases h1 : LMonoTy.tcons "Heap" [] = h.sort.toMonoTy <;>
    by_cases h2 : LMonoTy.tcons "Ref" [] = o.sort.toMonoTy <;>
    by_cases h3 : t = w.sort.toMonoTy <;>
    simp only [guard, heapTy, h1, ↓reduceIte, Option.pure_def, LMonoTy.arrow, refTy, h2, fieldTy, h3,
      Option.bind_some, LMonoTy.isArrow, failure, Option.some.injEq, Option.bind_none,
      reduceCtorEq] at htc
  subst htc
  refine ⟨rfl, ?_⟩
  simp only [LTy.toMonoType?, heapTy, LExpr.denoteEvalResult, LSort.toMonoTy_substTyVars, h1]

/-- The assignments of a lowered field write, `$heap$obj := o` and `$heap :=
Heap.write($heap, $heap$obj, C.f, e)`, `t` the field's erased type, run in a store `σ'` that
agrees with the source store `σ` off the heap's names, whose `$heap` holds the source heap `h`
and whose `$heap$obj` holds a reference: to a store that agrees with `σ` off the heap's names,
with the source heap after the write in `$heap`. -/
theorem write_runs {f : Fac} {σ σ' : Store} {o e : Expr} {t : LMonoTy} {r : FieldRef}
    {md : MD} {h v w h' : SemValue} (hwf : WellFormedSemanticEvalVar (P := Core.Expression) f)
    (hσ : OffHeap σ σ') (ho : ExprOffHeap o) (he : ExprOffHeap e)
    (hv : Core.Expression.eval f σ o = some v) (hw : Core.Expression.eval f σ e = some w)
    (hwt : IsOfTy f w t)
    (ha : apiHolds f [("$h", h), ("$o", v)] (allocatedT (apiVar "$h") (apiVar "$o")))
    (hh' : apiEval f [("$h", h), ("$o", v), ("$w", w)]
      (writeT t (apiVar "$h") (apiVar "$o") (fieldConst r t) (apiVar "$w")) = some h')
    (hh : σ' (ident heapVar) = some h)
    (hobj : ∃ u, σ' (ident objVar) = some u ∧ IsOfTy f u refTy)
    {hp : SemValue} (hsv : SafeRef f hp v) :
    ∃ σ₁ σ₂,
      EvalCmdE Core.Expression f σ' (.set (ident objVar) (.det o) md) σ₁ [] ∧
      EvalCmdE Core.Expression f σ₁ (.set (ident heapVar) (.det (writeT t (mkFvar heapVar)
        (mkFvar objVar) (fieldConst r t) e)) md) σ₂ [] ∧
      OffHeap σ σ₂ ∧ σ₂ (ident heapVar) = some h' ∧ σ₂ (ident objVar) = some v ∧
      (∀ y u, σ₁ y = some u → σ' y ≠ some u → SafeRef f hp u) ∧
      (∀ y u, σ₂ y = some u → σ₁ y ≠ some u → SafeRef f hp u) := by
  obtain ⟨hvr, hht⟩ := allocated_isRef ha
  obtain ⟨u₁, hu₁, hu₁t⟩ := hobj
  have hoh := objVar_ne_heapVar
  let σ₁ := bind σ' (ident objVar) v
  have h₁h : σ₁ (ident heapVar) = some h := by simp [σ₁, bind, Ne.symm hoh, hh]
  have he₁ : Core.Expression.eval f σ₁ e = some w :=
    (eval_offHeap he (σ' := σ₁) fun x hx => by simp [σ₁, bind, ne_objVar hx, hσ x hx]).trans hw
  refine ⟨σ₁, bind σ₁ (ident heapVar) h',
    set_runs hwf ((eval_offHeap ho hσ).trans hv) hu₁ hu₁t hvr,
    set_runs hwf ((eval_writeT_api hht hvr hwt (LExpr.denoteEval_fvar h₁h hht.1)
      (LExpr.denoteEval_fvar (by simp [σ₁, bind, ident]) hvr.1) he₁).trans hh') h₁h hht
      (write_isHeap hh'), fun x hx => ?_, by simp [bind], by simp [σ₁, bind, hoh], bind_safe hsv,
    bind_safe (safeRef_of_isOfTy (write_isHeap hh') (by simp [heapTy, refTy])
      (by simp [heapTy, compositeTy]) (by decide))⟩
  simp [σ₁, bind, ne_heapVar hx, ne_objVar hx, hσ x hx]

/-- The lowered field read `$heap$obj := o; x := Heap.read($heap, $heap$obj, C.f)` runs in a
store `σ'` that agrees with the source store `σ` off the heap's names, whose `$heap` holds the
source heap `h` and whose `$heap$obj` holds a reference: to a store that agrees off the heap's
names with the source store `σₛ` after the read. -/
theorem read_runs {f : Fac} {σ σ' σₛ : Store} {x : Core.Expression.Ident} {o : Expr}
    {t : LMonoTy} {r : FieldRef} {md : MD} {h v w : SemValue}
    (hwf : WellFormedSemanticEvalVar (P := Core.Expression) f)
    (hσ : OffHeap σ σ') (ho : ExprOffHeap o) (hx : ¬ pfx.isPrefixOf x.name)
    (hv : Core.Expression.eval f σ o = some v)
    (ha : apiHolds f [("$h", h), ("$o", v)] (allocatedT (apiVar "$h") (apiVar "$o")))
    (hr : apiEval f [("$h", h), ("$o", v)]
      (readT t (apiVar "$h") (apiVar "$o") (fieldConst r t)) = some w)
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) f σ x w)
    (hup : UpdateState Core.Expression σ x w σₛ)
    (hh : σ' (ident heapVar) = some h)
    (hobj : ∃ u, σ' (ident objVar) = some u ∧ IsOfTy f u refTy)
    {hp : SemValue} (hsv : SafeRef f hp v) (hsw : SafeRef f hp w) :
    ∃ σ₁ σ₂,
      EvalCmdE Core.Expression f σ' (.set (ident objVar) (.det o) md) σ₁ [] ∧
      EvalCmdE Core.Expression f σ₁ (.set x (.det (readT t (mkFvar heapVar) (mkFvar objVar)
        (fieldConst r t))) md) σ₂ [] ∧
      OffHeap σₛ σ₂ ∧ σ₂ (ident heapVar) = some h ∧ σ₂ (ident objVar) = some v ∧
      (∀ y u, σ₁ y = some u → σ' y ≠ some u → SafeRef f hp u) ∧
      (∀ y u, σ₂ y = some u → σ₁ y ≠ some u → SafeRef f hp u) := by
  obtain ⟨u, hu, hut⟩ := hobj
  obtain ⟨prev, ty, hp, hpt, hwt⟩ := hst
  have hoh := objVar_ne_heapVar
  cases hup with
  | update _ hs hrest =>
  refine ⟨bind σ' (ident objVar) v, _,
    set_runs hwf ((eval_offHeap ho hσ).trans hv) hu hut (allocated_isRef ha).1,
    set_runs hwf ?_ (by simp [bind, ne_objVar hx, hσ x hx, hp]) hpt hwt, fun y hy => ?_,
    by simp [bind, Ne.symm (ne_heapVar hx), Ne.symm hoh, hh], by simp [bind, Ne.symm (ne_objVar hx)],
    bind_safe hsv, bind_safe hsw⟩
  · rw [readT_lowered t r, eval_apiRename₂ (h := h) (o := v) (freeVars_readT t r) (by simp [bind, Ne.symm hoh, hh])
      (by simp [bind])]
    exact hr
  · by_cases hyx : y = x
    · subst hyx
      simp [bind, hs]
    · simp [bind, hyx, ne_objVar hy, hσ y hy, hrest y (Ne.symm hyx)]

/-! ## The lowered commands simulate the input's

A heap command of the input steps a block of the input; its lowered commands, with the
constraint checks the relation runs after each of them (`checkedCmd`), step the output's block
from a state related to the input's: the stores agree off the heap's names and `$heap` holds the
input's heap. The output's traces are the input's with assertions inserted. -/

/-- The checks of a constraint that assert it are assertions. -/
private theorem checkOf_assert {Γ : UnorderedProgram} {t : String} {e : Expr} {md : MD} :
    ∀ c ∈ checkOf Γ true t e md, ∃ l e m, c = .assert l e m := by
  intro c hc
  simp only [checkOf] at hc
  split at hc
  · simp at hc
  · simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
    exact ⟨_, _, _, hc⟩

/-- The constraint checks of a deterministic write are assertions. -/
private theorem checkVar_assert {Γ : UnorderedProgram} {vars : List (String × String)}
    {x : Core.Expression.Ident} {md : MD} :
    ∀ c ∈ checkVar Γ vars true x md, ∃ l e m, c = .assert l e m := by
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

/-- An assertion runs, keeping the state; its event is an assertion. -/
private theorem assert_runs (Γ : UnorderedProgram) (s : CState) (l : String) (e : Expr) (m : MD) :
    ∃ a, EvalIRCmd Γ s (.cmd (.assert l e m)) s [.assert a] := by
  cases hr : (Cmd.assert l e m).readsHeap
  · exact ⟨_, .base .eval_assert (fun _ _ h hne => absurd h hne) hr⟩
  · exact ⟨_, .check hr .eval_assert⟩

/-- Assertions run in turn: they keep the state, and their events are assertions. -/
private theorem asserts_run (Γ : UnorderedProgram) (ρ : Imperative.Env Core.Expression)
    (hp : SemValue) (ex : Option SemValue) :
    ∀ cs : List (Cmd Core.Expression), (∀ c ∈ cs, ∃ l e m, c = .assert l e m) →
      ∃ evs, RunsNormally Γ ⟨ρ, hp, ex⟩ (cs.map .cmd) ⟨ρ, hp, ex⟩ evs ∧
        HTrace [] evs
  | [], _ => ⟨[], .nil, .nil⟩
  | c :: cs, h => by
    obtain ⟨l, e, m, rfl⟩ := h c (List.mem_cons_self ..)
    obtain ⟨evs, hr, ht⟩ := asserts_run Γ ρ hp ex cs fun c hc => h c (List.mem_cons_of_mem _ hc)
    exact ⟨_, .cons (assert_runs Γ _ l e m).choose_spec rfl hr, .assert ht⟩

/-- A deterministic write that runs runs with its constraint checks, whose events are
assertions. -/
private theorem set_checked_runs {Γ : UnorderedProgram} {ρ : Imperative.Env Core.Expression}
    {hp : SemValue} {vars : List (String × String)} {x : Core.Expression.Ident} {e : Expr}
    {md : MD} {σ₁ : Store} {ex : Option SemValue}
    (h : EvalCmdE Core.Expression ρ.factory ρ.store (.set x (.det (eraseExpr Γ e)) md) σ₁ [])
    (hs : ∀ y u, σ₁ y = some u → ρ.store y ≠ some u → SafeRef ρ.factory hp u) :
    ∃ evs, RunsNormally Γ ⟨ρ, hp, ex⟩ (checkedCmd Γ vars (.cmd (.set x (.det e) md)))
      ⟨{ ρ with store := σ₁ }, hp, ex⟩ evs ∧ HTrace [] evs := by
  obtain ⟨evs, hr, ht⟩ := asserts_run Γ { ρ with store := σ₁ } hp ex _ checkVar_assert
  exact ⟨_, .cons (.base h hs rfl) rfl hr, ht⟩

/-- Assertions run with their constraint checks, which are themselves, and their events are
assertions. -/
private theorem asserts_checked_run (Γ : UnorderedProgram) (ρ : Imperative.Env Core.Expression)
    (hp : SemValue) (ex : Option SemValue) (vars : List (String × String)) :
    ∀ cs : List (Cmd Core.Expression), (∀ c ∈ cs, ∃ l e m, c = .assert l e m) →
      ∃ evs, RunsNormally Γ ⟨ρ, hp, ex⟩ ((cs.map .cmd).flatMap (checkedCmd Γ vars)) ⟨ρ, hp, ex⟩
        evs ∧
        HTrace [] evs
  | [], _ => ⟨[], .nil, .nil⟩
  | c :: cs, h => by
    obtain ⟨l, e, m, rfl⟩ := h c (List.mem_cons_self ..)
    obtain ⟨evs, hr, ht⟩ :=
      asserts_checked_run Γ ρ hp ex vars cs fun c hc => h c (List.mem_cons_of_mem _ hc)
    exact ⟨_, .cons (assert_runs Γ _ l e m).choose_spec rfl hr, .assert ht⟩

/-- A field write of the input is simulated by its lowered commands with their constraint
checks. The output runs them from a store `σ'` that agrees with the input's off the heap's
names, whose `$heap` holds the input's heap and whose `$heap$obj` holds a reference. It reaches
a store that agrees with the input's after the write off the heap's names, with the heap after
the write in `$heap`; its events are assertions, and the input's write emits none. -/
theorem writeField_simulates {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {s s₁ : CState} {σ' : Store} {hp : SemValue} {o e : Expr} {r : FieldRef} {md : MD}
    {evs : Trace Core.Expression} {cs : List IRCmd} {rv : List String} (vars : List
    (String × String))
    (h : EvalIRCmd Γ s (.writeField o r e md) s₁ evs)
    (hcs : lowerCmd Γ rv (.writeField o r e md) = .ok cs)
    (hwf : WellFormedSemanticEvalVar (P := Core.Expression) s.env.factory)
    (hσ : OffHeap s.env.store σ') (hh : σ' (ident heapVar) = some s.heap)
    (ho : ExprOffHeap (eraseExpr Γ o)) (he : ExprOffHeap (eraseExpr Γ e))
    (hobj : ∃ u, σ' (ident objVar) = some u ∧ IsOfTy s.env.factory u refTy)
    (hg : AllocGrows s.env.factory s.heap hp) (hrecv : RecvRef Γ s.env.factory s.env.store o) :
    ∃ σ₁' evs', RunsNormally Γ' ⟨{ s.env with store := σ' }, hp, s.exn⟩
        (cs.flatMap (checkedCmd Γ' vars)) ⟨{ s.env with store := σ₁' }, hp, s.exn⟩ evs' ∧
      HTrace evs evs' ∧ s₁.env = s.env ∧
      OffHeap s₁.env.store σ₁' ∧ σ₁' (ident heapVar) = some s₁.heap ∧
      ∃ u, σ₁' (ident objVar) = some u ∧ IsOfTy s.env.factory u refTy := by
  cases h with
  | @writeField _ _ _ _ _ v rr w d h' hv hro ha hw hsw hd hty hwr =>
  have hrr := refOf_ref hro (hrecv _ hv)
  subst rr
  obtain ⟨d', hd', rfl⟩ := lowerCmd_writeField hcs
  cases hd.symm.trans hd'
  obtain ⟨hm, hx, -⟩ := run_erase hrun
  have hwT := eraseExpr_writeT (r := r) (a := heapVar) (b := objVar) (e := e)
    (by rw [hm]; exact run_eraseMono_heapTy hrun)
    (by rw [hm]; exact run_eraseMono_refTy hrun) (by rw [hm]; exact run_eraseMono_field hrun hd)
  obtain ⟨σ₁, σ₂, h₁, h₂, hσ₂, hh₂, ho₂, hs₁, hs₂⟩ :=
    write_runs (md := md) hwf hσ ho he hv hw hty ha hwr hh hobj
      (SafeRef.mono hg (safeRef_of_ref (allocated_isRef ha).1 (.inr ha)))
  obtain ⟨ev₁, r₁, t₁⟩ := set_checked_runs (Γ := Γ') (ρ := { s.env with store := σ' }) (hp := hp)
    (ex := s.exn) (vars := vars) (e := o) (hx ▸ h₁) hs₁
  obtain ⟨ev₂, r₂, t₂⟩ := asserts_checked_run Γ' { s.env with store := σ₁ } hp s.exn vars _
    checkOf_assert
  obtain ⟨ev₃, r₃, t₃⟩ := set_checked_runs (Γ := Γ') (ρ := { s.env with store := σ₁ }) (hp := hp)
    (ex := s.exn) (vars := vars) (e := writeT (fieldMonoTy Γ d) (mkFvar heapVar) (mkFvar objVar)
      (fieldConst r (fieldMonoTy Γ d)) e) (by rw [hwT, hx]; exact h₂) hs₂
  refine ⟨σ₂, ev₁ ++ (ev₂ ++ ev₃), ?_, ?_, rfl, hσ₂, hh₂, _, ho₂, (allocated_isRef ha).1⟩
  · simpa [setTo] using r₁.append (r₂.append r₃)
  · simpa using t₁.append (t₂.append t₃)

/-- A field read of the input is simulated by the commands of its lowering up to the cast's
assignment: the receiver's assignment with its constraint checks, the assumption that the
value read is null or allocated for a field of a reference type, and the assignment of the
value read. The output runs them from a store `σ'` that agrees with the input's off the heap's
names, whose `$heap` holds the input's heap and whose `$heap$obj` holds a reference. It reaches
a store that agrees with the input's after the read off the heap's names; its events are the
input's with assertions inserted. -/
theorem readField_simulates {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {s s₁ : CState} {σ' : Store} {hp : SemValue} {x : Core.Expression.Ident} {o : Expr}
    {r : FieldRef} {md : MD} {evs : Trace Core.Expression} {d : FieldDecl} (vars : List
    (String × String))
    (h : EvalIRCmd Γ s (.readField x o r md) s₁ evs) (hd : Γ.findField? r = some d)
    (hwf : WellFormedSemanticEvalVar (P := Core.Expression) s.env.factory)
    (hσ : OffHeap s.env.store σ') (hh : σ' (ident heapVar) = some s.heap)
    (ho : ExprOffHeap (eraseExpr Γ o)) (hx : ¬ pfx.isPrefixOf x.name)
    (hobj : ∃ u, σ' (ident objVar) = some u ∧ IsOfTy s.env.factory u refTy)
    (hg : AllocGrows s.env.factory s.heap hp) (hcl : HeapClosed Γ s.env.factory s.heap)
    (hrecv : RecvRef Γ s.env.factory s.env.store o) (hno : fieldMonoTy Γ d ≠ compositeTy) :
    ∃ σ₁' evs', RunsNormally Γ' ⟨{ s.env with store := σ' }, hp, s.exn⟩
        (checkedCmd Γ' vars (setTo objVar o md) ++
          ((if fieldMonoTy Γ d = refTy then [.cmd (.assume "allocated" (readAllocatedT r) md)]
            else []).flatMap (checkedCmd Γ' vars)) ++
          [.cmd (.set x (.det (readT (fieldMonoTy Γ d) (mkFvar heapVar) (mkFvar objVar)
            (fieldConst r (fieldMonoTy Γ d)))) md)])
        ⟨{ s.env with store := σ₁' }, hp, s.exn⟩ evs' ∧
      HTrace evs evs' ∧
      s₁.env.factory = s.env.factory ∧ s₁.heap = s.heap ∧
      OffHeap s₁.env.store σ₁' ∧ σ₁' (ident heapVar) = some s.heap ∧
      ∃ u, σ₁' (ident objVar) = some u ∧ IsOfTy s.env.factory u refTy := by
  cases h with
  | @readField _ _ _ _ _ v rr d' w σₛ hv hro ha hd' hrd hst hup =>
  have hrr := refOf_ref hro (hrecv _ hv)
  subst rr
  cases hd.symm.trans hd'
  obtain ⟨hm, hex, -⟩ := run_erase hrun
  have hrT := eraseExpr_readT (r := r) (a := heapVar) (b := objVar)
    (by rw [hm]; exact run_eraseMono_heapTy hrun) (by rw [hm]; exact run_eraseMono_refTy hrun)
    (by rw [hm]; exact run_eraseMono_field hrun hd)
  obtain ⟨σ₁, σ₂, h₁, h₂, hσ₂, hh₂, ho₂, hs₁, hs₂⟩ :=
    read_runs (md := md) hwf hσ ho hx hv ha hrd hst hup hh hobj
      (SafeRef.mono hg (safeRef_of_ref (allocated_isRef ha).1 (.inr ha)))
      ((hcl.1 r d hd v w (allocated_isRef ha).1 hrd).mono hg)
  have hσ₁ : σ₁ (ident heapVar) = some s.heap ∧ σ₁ (ident objVar) = some v := by
    cases h₁ with
    | eval_set he₁ hu₁ _ _ =>
    cases hu₁ with
    | update _ hs hrest =>
    rw [eval_offHeap ho hσ] at he₁
    obtain rfl := Option.some.inj (he₁.symm.trans hv)
    exact ⟨(hrest _ objVar_ne_heapVar).trans hh, hs⟩
  obtain ⟨ev₁, r₁, t₁⟩ := set_checked_runs (Γ := Γ') (ρ := { s.env with store := σ' }) (hp := hp)
    (ex := s.exn) (vars := vars) (e := o) (hex ▸ h₁) hs₁
  have h₂' := hrT.symm ▸ h₂
  have r₃ : RunsNormally Γ' ⟨{ s.env with store := σ₁ }, hp, s.exn⟩
      [.cmd (.set x (.det (readT (fieldMonoTy Γ d) (mkFvar heapVar) (mkFvar objVar)
        (fieldConst r (fieldMonoTy Γ d)))) md)] ⟨{ s.env with store := σ₂ }, hp, s.exn⟩ [] :=
    .cons (evs := []) (evs' := [])
      (EvalIRCmd.base (s := ⟨{ s.env with store := σ₁ }, hp, s.exn⟩)
      (c := .set x (.det (readT (fieldMonoTy Γ d) (mkFvar heapVar) (mkFvar objVar)
        (fieldConst r (fieldMonoTy Γ d)))) md) h₂' hs₂ rfl) rfl .nil
  by_cases hT : fieldMonoTy Γ d = refTy
  · have r₂ : RunsNormally Γ' ⟨{ s.env with store := σ₁ }, hp, s.exn⟩
        ([.cmd (.assume "allocated" (readAllocatedT r) md)])
        ⟨{ s.env with store := σ₁ }, hp, s.exn⟩
        ([.assume { factory := s.env.factory, store := σ₁, label := "allocated",
                    expr := eraseExpr Γ' (readAllocatedT r), metadata := md }]) :=
      .cons (evs' := []) (by
        have := EvalIRCmd.check (Γ := Γ') (s := ⟨{ s.env with store := σ₁ }, hp, s.exn⟩)
          (c := .assume "allocated" (readAllocatedT r) md) rfl .eval_assume
        rwa [heapStore_bound hσ₁.1] at this) rfl .nil
    have hsv : Event.SameValue (fun _ => True)
        (.assume { factory := s.env.factory,
                   store := bindStore [(readHeapVar, s.heap), (readObjVar, v)],
                   label := "allocated", expr := eraseExpr Γ (readAllocatedT r), metadata := md })
        (.assume { factory := s.env.factory, store := σ₁, label := "allocated",
                   expr := eraseExpr Γ' (readAllocatedT r), metadata := md }) :=
      ⟨rfl, rfl, trivial, rfl, by rw [hex], by rw [hex]; exact eval_readAllocated hσ₁.1 hσ₁.2⟩
    rw [ite_eq_left hT]
    refine ⟨σ₂, _, (r₁.append r₂).append r₃, ?_, rfl, rfl, hσ₂, hh₂, _, ho₂,
      (allocated_isRef ha).1⟩
    simpa [readEvents, hT] using t₁.append (HTrace.keep hsv .nil)
  · rw [ite_eq_right hT]
    refine ⟨σ₂, _, (r₁.append .nil).append r₃, ?_, rfl, rfl, hσ₂, hh₂, _, ho₂,
      (allocated_isRef ha).1⟩
    simpa [readEvents, hT, hno] using t₁

/-- A constraint check reads only the composites and the constrained types. -/
theorem checkOf_congr {Γ Γ' : UnorderedProgram} (hk : Γ'.composites = Γ.composites)
    (hc : Γ'.constrained = Γ.constrained) : checkOf Γ' = checkOf Γ := by
  have hn : isCompositeName Γ' = isCompositeName Γ := by
    funext n; simp only [isCompositeName, isClassName, hk]
  have hs : semConstrained Γ' = semConstrained Γ := by simp only [semConstrained, hn, hc]
  funext a t e md; simp only [checkOf, hs]

/-- The checks the relation runs after the lowered cast of a field read are the checks it runs
after the input's read, when the two programs have the same constrained types and the running
procedures the same constrained type for the variable read into. -/
theorem checkedCmd_cast_read {Γ Γ' : UnorderedProgram} (hk : Γ'.composites = Γ.composites)
    (hc : Γ'.constrained = Γ.constrained)
    {vars vars' : List (String × String)} {x : Core.Expression.Ident} {o e : Expr}
    {r : FieldRef} {md : MD} {d : FieldDecl} (hd : Γ.findField? r = some d)
    (hl : vars'.lookup x.name = vars.lookup x.name) :
    checkedCmd Γ' vars' (.cast x (mangle (fieldDeclTy d)) e .assume md) =
      .cmd (.set x (.det e) md) :: (checkedCmd Γ vars (.readField x o r md)).tail := by
  simp [checkedCmd, hd, checkOf_congr hk hc, checkVar, hl,
    show (CastMode.assume == .check) = false from rfl]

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

/-- A base command of the input that names no variable with the prefix `$heap` once erased is
simulated by itself in the output, from a store that agrees with the input's off the heap's
names: to a store that again agrees off those names and keeps the heap's names, with events of
the same values. -/
theorem base_simulates {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {s s₁ : CState} {σ' : Store} {hp : SemValue} {c : Cmd Core.Expression}
    {evs : Trace Core.Expression} (h : EvalIRCmd Γ s (.cmd c) s₁ evs) (hc : CmdOffHeap
    (eraseCmd Γ c))
    (hσ : OffHeap s.env.store σ') (hg : AllocGrows s.env.factory s.heap hp) :
    ∃ σ₁' evs', EvalIRCmd Γ' ⟨{ s.env with store := σ' }, hp, s.exn⟩ (.cmd c)
        ⟨{ s.env with store := σ₁' }, hp, s.exn⟩ evs' ∧
      HTrace evs evs' ∧ s₁.exn = s.exn ∧
      s₁.env.factory = s.env.factory ∧ s₁.heap = s.heap ∧ OffHeap s₁.env.store σ₁' ∧
      ∀ y : Core.Expression.Ident, pfx.isPrefixOf y.name → σ₁' y = σ' y := by
  obtain ⟨-, hx, ht⟩ := run_erase hrun
  have he : eraseCmd Γ' c = eraseCmd Γ c := by simp only [eraseCmd, hx, ht]
  cases h with
  | baseState hbs hsafe hrh =>
    obtain ⟨_, hb, rfl⟩ := evalCState_iff.1 hbs
    obtain ⟨σ₁', evs', hb', hσ₁, hk, hr⟩ := evalCmdE_offHeap hb hc hσ
    have hs' : ∀ y u, σ₁' y = some u → σ' y ≠ some u →
        WriteSafe s.env.factory hp u := by
      intro y u hy hne
      by_cases hp' : pfx.isPrefixOf y.name
      · exact absurd ((hk y hp').symm.trans hy) hne
      · rw [hσ₁ y hp'] at hy
        rw [hσ y hp'] at hne
        exact (hsafe y u hy hne).imp_left (·.mono hg)
    exact ⟨σ₁', evs', .baseState (evalCState_iff.2 ⟨σ₁', he ▸ hb', rfl⟩) hs' hrh,
      HTrace.of_rel₂ hr, rfl, rfl, rfl, hσ₁, hk⟩
  | check hrh hb =>
    obtain ⟨σ₁', evs', hb', -, -, hr⟩ :=
      evalCmdE_offHeap hb hc (offHeap_heapStore (h' := hp) hσ)
    exact ⟨σ', evs', .check hrh (he ▸ hb'), HTrace.of_rel₂ hr, rfl, rfl, rfl, hσ,
      fun _ _ => rfl⟩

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
private theorem decls_varsAgree {Γ : UnorderedProgram} (refIns : List Core.Expression.Ident) :
    ∀ (ts : List (String × LMonoTy)), (∀ p ∈ ts, pfx.isPrefixOf p.1) →
      ∀ m, VarsAgree
        (((refIns.map fun x => assumeSafe x .empty) ++
          ts.map fun (x, t) => IRCmd.cmd (.init (ident x) (mono t) .nondet .empty)).foldl
          (varStep Γ) m) m := by
  intro ts hts m
  rw [List.foldl_append]
  have ha : ∀ m, (refIns.map fun x => assumeSafe x .empty).foldl (varStep Γ) m = m := by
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
  rcases temps_cases hp with rfl | rfl | rfl | ⟨h, -⟩
  · exact pfx_isPrefixOf "$obj"
  · exact pfx_isPrefixOf "$idx"
  · exact pfx_isPrefixOf "$len"
  · rw [h]; exact pfx_isPrefixOf "$val"

/-- Commands that each add no constrained variable add none. -/
private theorem foldl_varStep_of {Γ : UnorderedProgram} : ∀ {l : List IRCmd}
    {m : List (String × String)}, (∀ c ∈ l, ∀ m, varStep Γ m c = m) → l.foldl (varStep Γ) m = m
  | [], _, _ => rfl
  | c :: _, _, h => by
    rw [List.foldl_cons, h c (List.mem_cons_self ..)]
    exact foldl_varStep_of fun c hc => h c (List.mem_cons_of_mem _ hc)

/-- The commands of a lowered field write add no constrained variable. -/
private theorem writeCmds_varStep (Γ : UnorderedProgram) (r : FieldRef) (d : FieldDecl) (e : Expr)
    (md : MD) : ∀ c ∈ writeCmds Γ r d e md, ∀ m, varStep Γ m c = m := by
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
private theorem lowerCmd_varStep {Γ : UnorderedProgram} {rv : List String} {c : IRCmd}
    {cs : List IRCmd} (h₀ : lowerCmd Γ rv c = .ok cs) (m : List (String × String)) :
    cs.foldl (varStep Γ) m = varStep Γ m c := by
  have hd : ∀ c m, (nondetAssume Γ rv c).foldl (varStep Γ) m = m := by
    intro c m
    unfold nondetAssume
    split <;> (try split) <;> rfl
  cases c with
  | cmd c =>
    cases h₀
    simp only [List.foldl_cons, hd]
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
        · exact writeCmds_varStep Γ _ _ e md c hc
        · exact ih c hc
    refine foldl_varStep_of fun c hc m => ?_
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · rfl
    · rfl
    · exact hW c hc m
  | writeField o r e md =>
    obtain ⟨d, -, rfl⟩ := lowerCmd_writeField h₀
    refine foldl_varStep_of fun c hc m => ?_
    rcases List.mem_append.1 hc with hc | hc
    · rcases List.mem_append.1 hc with hc | hc
      · rw [List.mem_singleton.1 hc]; rfl
      · exact writeCmds_varStep Γ r d e md c (List.mem_append_left _ hc) m
    · rw [List.mem_singleton.1 hc]; rfl
  | readElem x a i ety md =>
    obtain ⟨m', rfl, rfl⟩ := lowerCmd_readElem h₀
    split <;> simp [varStep, setTo]
  | arrayLength x a md =>
    rw [lowerCmd_arrayLength h₀]
    simp [varStep, setTo]
  | newArray x ety n md =>
    obtain ⟨m', rfl, rfl⟩ := lowerCmd_newArray h₀
    simp [varStep, setTo]
  | writeElem a i v ety md =>
    obtain ⟨m', rfl, -, rfl⟩ := lowerCmd_writeElem h₀
    refine foldl_varStep_of fun c hc m => ?_
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hc
    rcases hc with ((rfl | rfl | rfl | rfl | rfl) | ⟨c', hc', rfl⟩) | rfl
    any_goals rfl
    revert hc'
    simp only [checkOf]
    split
    · simp
    · split <;> (intro hc'; simp only [List.mem_singleton] at hc'; subst hc'; rfl)
  | _ =>
    simp only [lowerCmd] at h₀ <;> try (cases h₀; rfl)
    all_goals first | cases h₀ | (split at h₀ <;> cases h₀)
    all_goals split <;> (try split) <;> rfl

/-- The lowered commands of a block add the constrained variables of the block's commands. -/
private theorem foldl_flatten_lowered {Γ : UnorderedProgram} {rv : List String}
    {cmds : List IRCmd} {css : List (List IRCmd)}
    (h : List.Rel₂ (fun c cs => lowerCmd Γ rv c = .ok cs) cmds css)
    (m : List (String × String)) :
    css.flatten.foldl (varStep Γ) m = cmds.foldl (varStep Γ) m := by
  induction h generalizing m with
  | nil => rfl
  | cons hc _ ih => rw [List.flatten_cons, List.foldl_append, lowerCmd_varStep hc, ih]; rfl

/-- Lowered blocks add the constrained variables of the blocks they lower. -/
private theorem blocks_foldl_lowered {Γ : UnorderedProgram} {rv : List String} :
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
    (ps : List (Core.Expression.Ident × LTy)) {refIns refPars : List Core.Expression.Ident}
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
    {refIns refPars : List Core.Expression.Ident} {b b' : Body} (hi : p'.inputs = p.inputs)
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

/-- A base command that assigns no name with the prefix `$heap` gets the same constraint checks
in the output as in the input. -/
theorem checkedCmd_base {Γ Γ' : UnorderedProgram} (hk : Γ'.composites = Γ.composites)
    (hc : Γ'.constrained = Γ.constrained)
    {vars vars' : List (String × String)} (hv : VarsAgree vars' vars) {c : Cmd Core.Expression}
    (hx : ∀ y ∈ assignedNames (.cmd c), ¬ pfx.isPrefixOf y) :
    checkedCmd Γ' vars' (.cmd c) = checkedCmd Γ vars (.cmd c) := by
  cases c with
  | init x t e md =>
    cases e <;> simp [checkedCmd, checkedBaseCmd,
      checkVar_congr hk hc hv (hx x.name (by simp [assignedNames]))]
  | set x e md =>
    cases e <;>
      simp [checkedCmd, checkedBaseCmd,
        checkVar_congr hk hc hv (hx x.name (by simp [assignedNames]))]
  | _ => rfl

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
          (programNames Γ ++ Γ.procedures.flatMap procVarNames ++ constraintVarNames Γ) with
      | some m => exact (h m hf).elim
      | none => simpa using List.find?_eq_none.mp hf n hn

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
    {refIns refPars : List Core.Expression.Ident} {b b' : Body} (hi : p'.inputs = p.inputs)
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
    {refIns refPars : List Core.Expression.Ident} {b b' : Body} (hi : p'.inputs = p.inputs)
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
command of the output reads, is a well-tagged heap that allocates the references the input's
heap allocates; the two states record the same exception. -/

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
  /-- The output's heap component allocates the references the input's heap allocates. -/
  outAlloc : ∀ o, IsOfTy s.env.factory o refTy →
    (apiHolds s.env.factory [("$h", s'.heap), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) ↔
      apiHolds s.env.factory [("$h", s.heap), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")))

/-- The input's heap is well tagged: it allocates the references of the output's heap
component, a well-tagged heap. -/
theorem StateRel.wellTagged {Γ : UnorderedProgram} {ts : List (String × LMonoTy)} {s s' : CState}
    (hs : StateRel Γ ts s s') : WellTagged Γ s.env.factory s.heap := fun o ho ha =>
  hs.outHeap.2 o ho ((hs.outAlloc o ho).mpr ha)

/-- A command the pass lowers to commands that end normally and stay in the block: every
command but a call, a virtual call, an allocation of an object or an array and a throw. -/
@[expose] def LocalCmd : IRCmd → Prop
  | .call .. | .virtualCall .. | .new .. | .newArray .. | .throw .. => False
  | _ => True

/-- A command names no variable with the prefix `$heap`: neither the free variables of its
erased expressions nor the variables it assigns. -/
@[expose] def CmdOff (Γ : UnorderedProgram) (c : IRCmd) : Prop :=
  (∀ e ∈ c.exprs, ExprOffHeap (eraseExpr Γ e)) ∧ ∀ y ∈ assignedNames c, ¬ pfx.isPrefixOf y

/-- The free variables of an expression with variables substituted are its own, which the
substitution leaves, or those of the substituted expressions. -/
theorem substFvars_freeVars (σ : List (String × Expr)) (e : Expr) :
    ∀ x ∈ (substFvars σ e).freeVars, (x ∈ e.freeVars ∧ σ.lookup x.1.name = none) ∨
      ∃ p ∈ σ, x ∈ p.2.freeVars := by
  induction e with
  | fvar m n ty =>
    intro x hx
    simp only [substFvars, mapExpr] at hx
    split at hx
    · rename_i e' he'
      obtain ⟨p, hp, he⟩ : ∃ p ∈ σ, p.2 = e' := by
        clear hx
        induction σ with
        | nil => simp [List.lookup] at he'
        | cons q σ ih =>
          simp only [List.lookup] at he'
          split at he'
          · exact ⟨q, .head _, Option.some.inj he'⟩
          · obtain ⟨p, hp, he⟩ := ih he'
            exact ⟨p, .tail _ hp, he⟩
      exact .inr ⟨p, hp, he ▸ hx⟩
    · rename_i hn
      simp only [LExpr.freeVars, List.mem_singleton] at hx
      subst hx
      exact .inl ⟨by simp [LExpr.freeVars], hn⟩
  | abs m n ty b ih =>
    intro x hx
    simp only [substFvars, mapExpr, LExpr.freeVars] at hx ⊢
    exact ih x hx
  | quant m k n ty tr b iht ihb =>
    intro x hx
    simp only [substFvars, mapExpr, LExpr.freeVars, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact (iht x hx).imp (fun h => ⟨.inl h.1, h.2⟩) id
    · exact (ihb x hx).imp (fun h => ⟨.inr h.1, h.2⟩) id
  | app m a b iha ihb =>
    intro x hx
    simp only [substFvars, mapExpr, LExpr.freeVars, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact (iha x hx).imp (fun h => ⟨.inl h.1, h.2⟩) id
    · exact (ihb x hx).imp (fun h => ⟨.inr h.1, h.2⟩) id
  | ite m c t e ihc iht ihe =>
    intro x hx
    simp only [substFvars, mapExpr, LExpr.freeVars, List.mem_append] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact (ihc x hx).imp (fun h => ⟨.inl (.inl h.1), h.2⟩) id
    · exact (iht x hx).imp (fun h => ⟨.inl (.inr h.1), h.2⟩) id
    · exact (ihe x hx).imp (fun h => ⟨.inr h.1, h.2⟩) id
  | eq m a b iha ihb =>
    intro x hx
    simp only [substFvars, mapExpr, LExpr.freeVars, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact (iha x hx).imp (fun h => ⟨.inl h.1, h.2⟩) id
    · exact (ihb x hx).imp (fun h => ⟨.inr h.1, h.2⟩) id
  | const | op | bvar =>
    intro x hx
    simp only [substFvars, mapExpr] at hx
    simp [LExpr.freeVars] at hx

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

/-- The free variables of a constraint conjoined with the allocation of the value of a class
(`compositeAllocT`) are the constraint's, `$heap`, and the binder. -/
theorem freeVars_classAlloc (a : Expr) (base : LTy) (b : String) :
    ∀ y ∈ (andT a (compositeAllocT base (mkFvar b))).freeVars,
      y ∈ a.freeVars ∨ y.1 = ident heapVar ∨ y.1.name = b := by
  intro y hy
  simp only [andT, compositeAllocT, allocatedT, apiCall, mkApp, mkCall, mkOp, mkFvar,
    WFLFunc.opExpr, LFunc.opExpr, LFuncDefined.opExpr, List.foldl_cons, List.foldl_nil,
    LExpr.freeVars, List.nil_append, List.mem_append, List.mem_singleton] at hy
  split at hy <;> rcases hy with h | h | h <;>
    simp_all [LExpr.freeVars, ident, heapVar, readHeapVar]


/-- The pass accepts only a program whose bodies bind their variables of a reference type only
at types that erase to `Ref` (`refVarsTyped`), and none of whose parameters is named `old g` for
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
              exact ⟨by simpa using h1, h2.1.1.1.1, h2.1.1.1.2, h2.1.1.2, h2.1.2⟩


/-- The constraints of the constrained types of `Γ` read no variable but their binder. -/
@[expose] def ConstraintsClosed (Γ : UnorderedProgram) : Prop :=
  ∀ c ∈ Γ.constrained, ∀ x ∈ HasFvars.getFvars (P := Core.Expression) c.constraint,
    x.name = c.binder.name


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
  rcases substFvars_freeVars _ _ _ hxa with ⟨hm, hl⟩ | ⟨q, hq, hx'⟩
  · have hq3 := hclosed c hc x.1 (by
      simp only [HasFvars.getFvars, Lambda.getVars_eq_freeVars_idents, List.mem_map]
      exact ⟨x, hm, rfl⟩)
    simp [List.lookup, hq3] at hl
  · simp only [List.mem_singleton] at hq
    subst hq
    exact hx'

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
  rcases substFvars_freeVars _ _ _ hxa with ⟨hm, hl⟩ | ⟨q, hq, hx'⟩
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    have hcl : x ∈ c₀.constraint.freeVars → x.1.name = c₀.binder.name := fun h =>
      hclosed c₀ hc₀ x.1 (by
        simp only [HasFvars.getFvars, Lambda.getVars_eq_freeVars_idents, List.mem_map]
        exact ⟨x, h, rfl⟩)
    dsimp only at hm hl
    split at hm
    · rename_i hk
      rcases freeVars_classAlloc _ _ _ _ hm with h | h | h
      · simp [hk, List.lookup, hcl h] at hl
      · exact .inr h
      · simp only at h; simp [hk, List.lookup, h] at hl
    · rename_i hk
      simp [hk, List.lookup, hcl hm] at hl
  · simp only [List.mem_singleton] at hq
    subst hq
    exact .inl hx'


/-- The pass accepts only a program whose constraints read no variable but their binder. -/
theorem run_constraintsClosed {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    ConstraintsClosed Γ := by
  have h := (run_refChecks hrun).2.2.2.2
  intro c hc x hx
  simp only [constraintsClosed, openConstraint?, Option.isNone_iff_eq_none, List.find?_eq_none,
    Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false, List.all_eq_true, beq_iff_eq] at h
  exact h c hc x hx


end -- public section

end Cortex.HeapExplicit
