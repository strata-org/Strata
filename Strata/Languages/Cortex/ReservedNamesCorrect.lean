/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerDispatchSim
public import Strata.Languages.Cortex.LowerDynamicSim
public import Strata.Languages.Cortex.InoutArgsCorrect
public import Strata.Languages.Cortex.CopyAssignedInputsCorrect
public import Strata.Languages.Cortex.PruneUnreachableCorrect
import all Strata.Languages.Cortex.Pipeline
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.AST
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicit
import all Strata.Languages.Cortex.LowerDispatchProps
import all Strata.Languages.Cortex.LowerDispatchSim
import all Strata.Languages.Cortex.LowerDynamicProps
import all Strata.Languages.Cortex.LowerDynamicSim
import all Strata.Languages.Cortex.InoutArgsProps
import all Strata.Languages.Cortex.InoutArgsCorrect
import all Strata.Languages.Cortex.CopyAssignedInputsCorrect
import all Strata.Languages.Cortex.PruneUnreachableCorrect
import all Strata.Languages.Cortex.LowerExceptions
import all Strata.Languages.Cortex.CopyAssignedInputs
import all Strata.Languages.Cortex.LowerDispatch

/-! # What the early checks of the routes to Core establish

`reservedNamesPass` and `boxNamesPass` return the program they accept
(`reservedNamesPass_overapproximates`, `boxNamesPass_overapproximates`). This file states, in the
form the phase theorems read them, the facts they check of that program.

## Key theorems

- `reservedNamesPass_ok`: a program `reservedNamesPass` accepts satisfies `ReservedNamesOk`.
- `reservedNamesPass_datatypesInhabited`: its datatypes are inhabited
  (`UnorderedProgram.datatypesInhabited`).
- `ReservedNamesOk.simCtx`: the premises of `LowerDispatch`'s theorem (`LowerDispatch.SimCtx`).
- `ReservedNamesOk.tempNamesFree`: the name premise of `InoutArgs`'s theorem.
- `ReservedNamesOk.copyNamesFree`, `ReservedNamesOk.inputsUndeclared`: the name premises of
  `CopyAssignedInputs`'s theorem.
- `ReservedNamesOk.labelsTyped`: the first two checks of `Body.Prunable`, the premise of
  `PruneUnreachable`'s theorem.
- `ReservedNamesOk.reachedDecl`, `ReservedNamesOk.targetDeclared`: the reached declarations and the
  declared call targets.
- `boxNamesPass_ok`: a program `boxNamesPass` accepts satisfies `LowerDynamic.BoxNamesFree` and
  `LowerDynamic.NamesFree LowerDynamic.boxTy LowerDynamic.dynamicTy`.
-/


namespace Cortex

open Imperative Lambda Cortex.Sem

public section

/-! ## The facts `reservedNamesPass` checks -/

/-- The facts `reservedNamesPass` checks of a program it accepts: no name the pass reads has a
reserved prefix, and each list of violations of a static check is empty. -/
structure ReservedNamesOk (Γ : UnorderedProgram) : Prop where
  /-- No name of the program has a reserved prefix. -/
  names : ∀ n ∈ programNames Γ, isReservedName n = false
  /-- Every override has the constrained parameter types and `throws` summary of its method. -/
  dispatch : dispatchMismatches Γ = []
  /-- No type a virtual call tests its receiver against is a constrained type's name. -/
  tests : constrainedTestTypes Γ = []
  /-- No composite and no constrained type is named `bool`. -/
  bool : boolTypes Γ = []
  /-- No body declares an input of its procedure. -/
  inputs : redeclaredInputs Γ = []
  /-- No body declares a variable at two types. -/
  types : retypedVars Γ = []
  /-- Every declared variable is declared in a block the entry reaches. -/
  reached : unreachedInits Γ = []
  /-- The blocks of each body have distinct labels. -/
  labels : duplicateLabels Γ = []
  /-- Every virtual call has a receiver. -/
  receivers : receiverlessCalls Γ = []
  /-- Every call target is a global, a parameter or a declared variable of the caller. -/
  targets : undeclaredTargets Γ = []
  /-- No procedure named like the unwrap of a nullable reference has an in-out position. -/
  unwraps : inoutUnwraps Γ = []

/-- A list that matches no pattern `a :: _` is empty. -/
private theorem nil_of_not_cons {α : Type} {l : List α} (h : ∀ a t, l = a :: t → False) :
    l = [] := by
  cases l with
  | nil => rfl
  | cons a t => exact (h a t rfl).elim

/-- **A program `reservedNamesPass` accepts** is its output and satisfies `ReservedNamesOk`. -/
theorem reservedNamesPass_ok {Γ : UnorderedProgram} {q : Program}
    (h : reservedNamesPass.run (.unordered Γ) = .ok q) : q = .unordered Γ ∧ ReservedNamesOk Γ := by
  simp only [reservedNamesPass, Pass.onUnordered] at h
  repeat (split at h; · cases h)
  rename_i h1 _ _ _ h2 _ h3 _ h4 _ h5 _ h6 _ h7 _ h8 _ h9 _ h10 _ h11 _ _
  cases h
  refine ⟨rfl, fun n hn => ?_, nil_of_not_cons fun a t e => h2 a.1 a.2 t e, nil_of_not_cons h3,
    nil_of_not_cons h4, nil_of_not_cons h5, nil_of_not_cons h6, nil_of_not_cons h7,
    nil_of_not_cons h8, nil_of_not_cons h9, nil_of_not_cons h10, nil_of_not_cons h11⟩
  cases hf : (programNames Γ).find? isReservedName with
  | some m => exact (h1 m hf).elim
  | none => simpa using List.find?_eq_none.1 hf n hn

/-- **A program `reservedNamesPass` accepts has inhabited datatypes**: each of its datatypes has a
value built from its constructors and `Null` (`UnorderedProgram.datatypesInhabited`). -/
theorem reservedNamesPass_datatypesInhabited {Γ : UnorderedProgram} {q : Program}
    (h : reservedNamesPass.run (.unordered Γ) = .ok q) : Γ.datatypesInhabited = true := by
  simp only [reservedNamesPass, Pass.onUnordered] at h
  repeat (split at h; · cases h)
  rename_i hd
  have hn := Option.eq_none_iff_forall_ne_some.2 fun e he => hd e he
  simp only [UnorderedProgram.datatypesInhabited, List.all_eq_true]
  intro d hm
  simpa using List.find?_eq_none.1 hn d hm

/-- A command of a body of a procedure is a command of `bodyCmds`. -/
theorem mem_bodyCmds {Γ : UnorderedProgram} {p : Procedure} (hp : p ∈ Γ.procedures) {b : Body}
    (hb : p.body = some b) {lb : Label × LBlock} (hlb : lb ∈ b.cfg.blocks) {c : IRCmd}
    (hc : c ∈ lb.2.cmds) : (p, b, c) ∈ bodyCmds Γ := by
  refine List.mem_flatMap.2 ⟨p, hp, ?_⟩
  rw [hb]
  exact List.mem_flatMap.2 ⟨lb, hlb, List.mem_map.2 ⟨c, hc, rfl⟩⟩

/-- A name of `programNames` has no reserved prefix `pre`. -/
theorem ReservedNamesOk.not_prefix {Γ : UnorderedProgram} (h : ReservedNamesOk Γ) {n : String}
    (hn : n ∈ programNames Γ) {pre : String} (hp : pre ∈ reservedPrefixes) :
    pre.isPrefixOf n = false := by
  have := h.names n hn
  simp only [isReservedName, List.any_eq_false, Bool.not_eq_true] at this
  exact this pre hp

/-- A string with the list prefix of `pre` has the prefix `pre`. -/
private theorem isPrefixOf_of_toList {pre s : String} (h : pre.toList <+: s.toList) :
    pre.isPrefixOf s = true := by
  unfold String.isPrefixOf
  rw [String.startsWith_string_iff]
  exact h

/-- The names of the procedures' variables are names of the program. -/
theorem procVarNames_mem {Γ : UnorderedProgram} {p : Procedure} (hp : p ∈ Γ.procedures)
    {n : String} (hn : n ∈ HeapExplicit.procVarNames p) : n ∈ programNames Γ := by
  simp only [programNames, List.mem_append, List.mem_flatMap]
  exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl ⟨p, hp, hn⟩)))))))))

/-- The variables of the constraints are names of the program. -/
theorem constraintVarNames_mem {Γ : UnorderedProgram} {n : String}
    (hn : n ∈ HeapExplicit.constraintVarNames Γ) : n ∈ programNames Γ := by
  simp only [programNames, List.mem_append]
  exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr hn)))))))))

/-- The labels of the bodies are names of the program. -/
theorem labels_mem {Γ : UnorderedProgram} {p : Procedure} (hp : p ∈ Γ.procedures) {b : Body}
    (hb : p.body = some b) {l : Label} (hl : l ∈ b.labels) : l ∈ programNames Γ := by
  simp only [programNames, List.mem_append]
  exact .inl (.inl (.inl (.inl (.inl (.inl (.inr
    (List.mem_flatMap.2 ⟨p, hp, by rw [hb]; exact hl⟩)))))))

/-- The variables of the procedures, of the constraints and of the witnesses and the globals are
names of the program. -/
theorem front_mem {Γ : UnorderedProgram} {n : String}
    (hn : n ∈ Γ.procedures.flatMap HeapExplicit.procVarNames ++
      HeapExplicit.constraintVarNames Γ ++ HeapExplicit.witnessVarNames Γ ++
      Γ.globals.map (·.1.name)) : n ∈ programNames Γ := by
  simp only [programNames, List.mem_append] at hn ⊢
  exact .inl (.inl (.inl (.inl (.inl (.inl (.inl hn))))))

/-- The composites' names are names of the program. -/
theorem composites_mem {Γ : UnorderedProgram} {c : CompositeDecl} (hc : c ∈ Γ.composites) :
    c.name ∈ programNames Γ := by
  simp only [programNames, List.mem_append]
  refine .inl (.inl (.inl (.inr ?_)))
  simp only [ProgramNames.declared, List.mem_append]
  exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (List.mem_map_of_mem hc)))))))

/-- A variable of a procedure has no reserved prefix. -/
theorem ReservedNamesOk.var {Γ : UnorderedProgram} (h : ReservedNamesOk Γ) {p : Procedure}
    (hp : p ∈ Γ.procedures) {n : String} (hn : n ∈ HeapExplicit.procVarNames p) {pre : String}
    (hpre : pre ∈ reservedPrefixes) : pre.isPrefixOf n = false :=
  h.not_prefix (procVarNames_mem hp hn) hpre

/-! ## The premises of `LowerDispatch` -/

/-- No label of a body has the prefix of the labels `LowerDispatch` adds. -/
private theorem labelsFree {Γ : UnorderedProgram} (h : ReservedNamesOk Γ) {p : Procedure}
    (hp : p ∈ Γ.procedures) {b : Body} (hb : p.body = some b) : LowerDispatch.LabelsFree b := by
  have hl : ∀ l ∈ b.labels, ¬ LowerDispatch.labelPfx.toList <+: l.toList := fun l hl hpre => by
    have := h.not_prefix (labels_mem hp hb hl) (pre := "$dispatch") (by decide)
    rw [show "$dispatch" = LowerDispatch.labelPfx from rfl, isPrefixOf_of_toList hpre] at this
    cases this
  refine ⟨fun lb hlb => hl _ (List.mem_append_left _ (List.mem_map_of_mem hlb)),
    fun hd hhd l hlc => hl _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨hd, hhd, .tail _ hlc⟩))⟩

/-- **The premises of `LowerDispatch`'s theorem** (`LowerDispatch.SimCtx`) hold of a program
`reservedNamesPass` accepts. -/
theorem ReservedNamesOk.simCtx {Γ : UnorderedProgram} (h : ReservedNamesOk Γ) :
    LowerDispatch.SimCtx Γ where
  dispatch p hp b hb lb hlb lhs owner meth args md hc dq hdq := by
    have h1 := List.flatMap_eq_nil_iff.1 h.dispatch _ (mem_bodyCmds hp hb hlb hc)
    simp only [List.filterMap_eq_nil_iff] at h1
    have h2 := h1 dq hdq
    split at h2
    · assumption
    · cases h2
  labels p hp b hb := labelsFree h hp hb
  receivers p hp b hb lb hlb lhs owner meth args md hc := by
    have h1 := List.flatMap_eq_nil_iff.1 h.receivers _ (mem_bodyCmds hp hb hlb hc)
    rintro rfl
    cases h1
  names n hn := by
    have hpf := fun pre (hp : pre ∈ reservedPrefixes) => h.not_prefix (front_mem hn) hp
    refine ⟨?_, fun hs => ?_⟩
    · rintro rfl
      have := hpf "$dispatch" (by decide)
      rw [isPrefixOf_of_toList (by simp [LowerDispatch.testVar])] at this
      cases this
    · rcases stampVar?_some hs with hp | rfl
      · have := hpf "old @" (by decide)
        rw [isPrefixOf_of_toList hp] at this
        cases this
      · have := hpf "old $dispatch" (by decide)
        rw [isPrefixOf_of_toList (by simp [LowerDispatch.testVar])] at this
        cases this
  bool := by
    have hb := h.bool
    simp only [boolTypes, List.filter_eq_nil_iff, List.mem_append, List.mem_map,
      beq_iff_eq] at hb
    have hcon : ∀ c ∈ Γ.constrained, c.name ≠ "bool" := fun c hc he => hb _ (.inr ⟨c, hc, rfl⟩) he
    have hcom : ∀ c ∈ Γ.composites, c.name ≠ "bool" := fun c hc he => hb _ (.inl ⟨c, hc, rfl⟩) he
    refine ⟨hcon, ?_⟩
    have h1 : Γ.constrained.find? (·.name == "bool") = none :=
      List.find?_eq_none.2 fun c hc => by simpa using hcon c hc
    have h2 : Γ.composites.find? (·.name == "bool") = none :=
      List.find?_eq_none.2 fun c hc => by simpa using hcom c hc
    simp [eraseMono, constrainedValueTy, constrainedBase, eraseRefs, isRefName,
      UnorderedProgram.findComposite?, Program.ctx, LMonoTy.bool, eraseRefsList, arrayElem?, h1, h2]
  tests p hp b hb lb hlb lhs owner meth args md hc d hd c hcm := by
    have h1 := List.flatMap_eq_nil_iff.1 h.tests _ (mem_bodyCmds hp hb hlb hc)
    simp only [List.filter_eq_nil_iff, List.any_eq_true, beq_iff_eq] at h1
    exact fun he => h1 d hd ⟨c, hcm, he⟩

/-! ## The name premises of `InoutArgs` and `CopyAssignedInputs` -/

/-- A parameter of a procedure is a variable of it. -/
private theorem param_var {p : Procedure} {xt : Core.Expression.Ident × LTy}
    (h : xt ∈ p.inputs ++ p.outputs) : xt.1.name ∈ HeapExplicit.procVarNames p :=
  List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem (f := fun xt : Core.Expression.Ident × LTy => xt.1.name) h))

/-- A variable a body uses or declares is a variable of its procedure. -/
private theorem body_var {p : Procedure} {b : Body} (hb : p.body = some b)
    {x : Core.Expression.Ident} (h : x ∈ b.used ++ b.declared) :
    x.name ∈ HeapExplicit.procVarNames p := by
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  rw [hb]
  exact List.mem_map_of_mem (f := fun x : Core.Expression.Ident => x.name)
    (List.mem_append_left _ h)

/-- A free variable of a precondition is a variable of its procedure. -/
private theorem requires_var {p : Procedure} {pre : Precondition} (hp : pre ∈ p.requires)
    {x : Core.Expression.Ident} (h : x ∈ HasFvars.getFvars (P := CortexExpression) pre.cond) :
    x.name ∈ HeapExplicit.procVarNames p :=
  List.mem_append_right _ (List.mem_map_of_mem (f := fun x : Core.Expression.Ident => x.name)
    (List.mem_append_left _ (List.mem_flatMap.2 ⟨pre, hp, h⟩)))

/-- A free variable of a postcondition is a variable of its procedure. -/
private theorem ensures_var {p : Procedure} {post : Postcondition} (hp : post ∈ p.ensures)
    {x : Core.Expression.Ident} (h : x ∈ HasFvars.getFvars (P := CortexExpression) post.cond) :
    x.name ∈ HeapExplicit.procVarNames p :=
  List.mem_append_right _ (List.mem_map_of_mem (f := fun x : Core.Expression.Ident => x.name)
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨post, hp, h⟩)))

/-- **`InoutArgs`' premise `tempNamesFree`** holds of a program `reservedNamesPass` accepts. -/
theorem ReservedNamesOk.tempNamesFree {Γ : UnorderedProgram} (h : ReservedNamesOk Γ) :
    InoutArgs.tempNamesFree Γ = true := by
  simp only [InoutArgs.tempNamesFree, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  intro n hn
  refine ⟨h.not_prefix (front_mem hn) (by decide), ?_⟩
  cases hs : stampVar? n with
  | none => rfl
  | some m =>
    simp only [Option.all_some]
    cases ht : InoutArgs.tempPfx.isPrefixOf m
    · rfl
    · rcases stampVar?_some hs with hp | rfl
      · have h1 := h.not_prefix (front_mem hn) (pre := "old @") (by decide)
        rw [isPrefixOf_of_toList hp] at h1
        cases h1
      · have h1 := h.not_prefix (front_mem hn) (pre := "old $inoutArg") (by decide)
        obtain ⟨t, ht'⟩ := CopyAssignedInputs.isPrefixOf_iff.1 ht
        rw [isPrefixOf_of_toList
          ⟨t, by simp [String.toList_append, ← ht', InoutArgs.tempPfx]⟩] at h1
        cases h1

/-- **`InoutArgs`' premise `unwrapNoInout`** holds of a program `reservedNamesPass` accepts. -/
theorem ReservedNamesOk.unwrapNoInout {Γ : UnorderedProgram} (h : ReservedNamesOk Γ) :
    InoutArgs.unwrapNoInout Γ = true := by
  have hu := h.unwraps
  simp only [inoutUnwraps, List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true', not_and] at hu
  simp only [InoutArgs.unwrapNoInout, List.all_eq_true, Bool.or_eq_true, bne_iff_ne]
  intro q hq
  by_cases hn : q.name = Sem.nullableValueName
  · exact .inr (by simpa using hu q hq hn)
  · exact .inl hn

/-- **`CopyAssignedInputs`' premise `copyNamesFree`** holds of a program `reservedNamesPass`
accepts. -/
theorem ReservedNamesOk.copyNamesFree {Γ : UnorderedProgram} (h : ReservedNamesOk Γ) :
    CopyAssignedInputs.copyNamesFree Γ = true := by
  have hv : ∀ p ∈ Γ.procedures, ∀ x : Core.Expression.Ident,
      x.name ∈ HeapExplicit.procVarNames p → CopyAssignedInputs.FreeName x = true :=
    fun p hp x hx => by
      have hn := fun (pre : String) (hpre : pre ∈ reservedPrefixes) =>
        h.not_prefix (procVarNames_mem hp hx) hpre
      simp [CopyAssignedInputs.FreeName, CopyAssignedInputs.IsCopyName,
        CopyAssignedInputs.IsStampName, CopyAssignedInputs.copyPrefix, hn "$copy$" (by decide),
        hn "@" (by decide), hn "old @" (by decide), hn "old $copy$" (by decide)]
  have hh : ∀ p ∈ Γ.procedures, ∀ x : Core.Expression.Ident,
      x.name ∈ HeapExplicit.procVarNames p → (x.name != Sem.readHeapVar) = true := by
    intro p hp x hx
    have hn := h.not_prefix (procVarNames_mem hp hx) (pre := "$heap") (by decide)
    refine bne_iff_ne.2 fun he => ?_
    have ht : "$heap".isPrefixOf Sem.readHeapVar = true :=
      isPrefixOf_of_toList (List.prefix_refl _)
    rw [he, ht] at hn
    cases hn
  simp only [CopyAssignedInputs.copyNamesFree, Bool.and_eq_true, List.all_eq_true]
  intro p hp
  refine ⟨⟨⟨fun xt hxt => hv p hp _ (param_var hxt),
    fun pre hpre x hx => hv p hp x (requires_var hpre hx)⟩,
    fun post hpost x hx => hv p hp x (ensures_var hpost hx)⟩, ?_⟩
  cases hb : p.body with
  | none => rfl
  | some b =>
    simp only [Option.all_some, Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun x hx => hv p hp x (body_var hb hx), fun xt hxt =>
      hh p hp _ (param_var (List.mem_append_left _ (List.mem_filter.1 hxt).1))⟩

/-- **`CopyAssignedInputs`' premise `inputsUndeclared`** holds of a program `reservedNamesPass`
accepts. -/
theorem ReservedNamesOk.inputsUndeclared {Γ : UnorderedProgram} (h : ReservedNamesOk Γ) :
    CopyAssignedInputs.inputsUndeclared Γ = true := by
  have hi := h.inputs
  simp only [redeclaredInputs, List.flatMap_eq_nil_iff] at hi
  simp only [CopyAssignedInputs.inputsUndeclared, List.all_eq_true]
  intro p hp
  have := hi p hp
  cases hb : p.body with
  | none => rfl
  | some b =>
    simp only [hb, Option.map_some, Option.getD_some, List.map_eq_nil_iff,
      List.filter_eq_nil_iff] at this
    simpa [Option.all_some, List.all_eq_true] using this

/-! ## The checks of `PruneUnreachable`, the reached declarations and the call targets -/

/-- **The first two checks of `Body.Prunable`**, distinct block labels and one declared type
per name, hold of every body of a program `reservedNamesPass` accepts. -/
theorem ReservedNamesOk.labelsTyped {Γ : UnorderedProgram} (h : ReservedNamesOk Γ) {p : Procedure}
    (hp : p ∈ Γ.procedures) {b : Body} (hb : p.body = some b) :
    (b.cfg.blocks.map Prod.fst).Nodup ∧
      ∀ a ∈ b.inits, ∀ a' ∈ b.inits, a.1.name = a'.1.name → a.2 = a'.2 := by
  have hl := List.flatMap_eq_nil_iff.1 h.labels p hp
  have ht := List.flatMap_eq_nil_iff.1 h.types p hp
  simp only [hb, Option.map_some, Option.getD_some] at hl ht
  refine ⟨?_, fun a ha a' ha' he => ?_⟩
  · split at hl
    · assumption
    · rename_i hnd
      refine absurd (List.nodup_iff_count.2 fun l => ?_) hnd
      by_cases hm : l ∈ b.cfg.blocks.map Prod.fst
      · have := List.filter_eq_nil_iff.1 hl l hm
        simpa using this
      · simp [List.count_eq_zero_of_not_mem hm]
  · simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.not_eq_true',
      Bool.not_eq_false, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at ht
    rcases ht a' ha' a ha with hne | heq
    · exact absurd he hne
    · exact heq

/-- **Every declared variable is declared in a reached block** of a body of a program
`reservedNamesPass` accepts: a block that the entry reaches through jumps and handlers
(`Body.reachedLabels`). -/
theorem ReservedNamesOk.reachedDecl {Γ : UnorderedProgram} (h : ReservedNamesOk Γ)
    {p : Procedure} (hp : p ∈ Γ.procedures) {b : Body} (hb : p.body = some b)
    {x : Core.Expression.Ident} (hx : x ∈ b.declared) :
    ∃ lb ∈ b.cfg.blocks, b.reachedLabels.contains lb.1 ∧ x ∈ lb.2.cmds.flatMap IRCmd.declared := by
  have hr := List.flatMap_eq_nil_iff.1 h.reached p hp
  simp only [hb, Option.map_some, Option.getD_some, List.map_eq_nil_iff,
    List.filter_eq_nil_iff, Bool.not_eq_true', List.elem_eq_mem, decide_eq_false_iff_not,
    Decidable.not_not] at hr
  obtain ⟨lb, hlb, hx'⟩ := List.mem_flatMap.1 (hr x hx)
  obtain ⟨hlb, hc⟩ := List.mem_filter.1 hlb
  exact ⟨lb, hlb, hc, hx'⟩

/-- **Every target of a call is declared** in a program `reservedNamesPass` accepts: it is a
global, a parameter of the caller or a variable an `init` of its body declares. -/
theorem ReservedNamesOk.targetDeclared {Γ : UnorderedProgram} (h : ReservedNamesOk Γ)
    {p : Procedure} (hp : p ∈ Γ.procedures) {b : Body} (hb : p.body = some b)
    {lb : Label × LBlock} (hlb : lb ∈ b.cfg.blocks) {c : IRCmd} (hc : c ∈ lb.2.cmds)
    {lhs : List Core.Expression.Ident} (hl : (∃ q args md, c = .call lhs q args md) ∨
      ∃ o m args md, c = .virtualCall lhs o m args md) {x : Core.Expression.Ident}
    (hx : x ∈ lhs) :
    x ∈ (Γ.globals ++ p.inputs ++ p.outputs).map Prod.fst ∨ x ∈ b.declared := by
  have ht := List.flatMap_eq_nil_iff.1 h.targets _ (mem_bodyCmds hp hb hlb hc)
  have hd : (Γ.globals ++ p.inputs ++ p.outputs).any (·.1 == x) || b.declared.contains x := by
    rcases hl with ⟨q, args, md, rfl⟩ | ⟨o, m, args, md, rfl⟩ <;>
    · have := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 ht) x hx
      simp only [Bool.not_eq_true', Bool.not_eq_false] at this
      exact this
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem,
    decide_eq_true_eq] at hd
  rcases hd with ⟨xt, hxt, rfl⟩ | hd
  · exact .inl (List.mem_map_of_mem hxt)
  · exact .inr hd

/-! ## What `boxNamesPass` checks -/

/-- A list prefix of `s ++ t` is a prefix of `s`, or a list of which `s` is a prefix. -/
private theorem prefix_cases {P s t : List Char} (h : P <+: s ++ t) :
    P <+: s ∨ s = P.take s.length ∧ s.length ≤ P.length := by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append s t) with h' | h'
  · exact .inl h'
  · exact .inr ⟨List.prefix_iff_eq_take.1 h', h'.length_le⟩

/-- A string with the prefix `pre` has its list prefix. -/
private theorem toList_of_isPrefixOf {pre s : String} (h : pre.isPrefixOf s = true) :
    pre.toList <+: s.toList := by
  unfold String.isPrefixOf at h
  rwa [String.startsWith_string_iff] at h

/-- The name `c ++ t` of the tag (`t = "$Tag"`) or of a field constant (`t = "." ++ f`) of a
composite `c` that is not named `$Box` and has neither the prefix `$Box$` nor `$Box.` has
neither the prefix `$Box$` nor `$Box..` of a box operator. -/
private theorem box_free {c t : String} (h0 : c ≠ "$Box") (h1 : "$Box$".isPrefixOf c = false)
    (h2 : "$Box.".isPrefixOf c = false) (ht : t = "$Tag" ∨ ∃ f : String, t = "." ++ f)
    {pre : String} (hpre : pre = "$Box$" ∨ pre = "$Box..") : pre.isPrefixOf (c ++ t) = false := by
  cases hp : pre.isPrefixOf (c ++ t) with
  | false => rfl
  | true =>
    exfalso
    have hl := toList_of_isPrefixOf hp
    rw [String.toList_append] at hl
    rcases prefix_cases hl with hP | ⟨hs, hle⟩
    · rcases hpre with rfl | rfl
      · rw [isPrefixOf_of_toList hP] at h1; cases h1
      · have : "$Box.".toList <+: c.toList :=
          (show "$Box.".toList <+: "$Box..".toList by simp).trans hP
        rw [isPrefixOf_of_toList this] at h2; cases h2
    · generalize hn : c.toList.length = n at hs hle
      rcases hpre with rfl | rfl <;> simp at hle <;>
        rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> (try omega) <;>
        simp only [String.reduceToList, List.take_zero, String.toList_eq_nil_iff, Nat.zero_add,
          List.take_succ_cons, Char.isValue, Nat.reduceAdd, List.take_nil] at hs <;>
        rw [hs] at hl <;> rcases ht with rfl | ⟨f, rfl⟩ <;>
        simp [String.toList_append] at hl
      all_goals first
        | (refine h0 (String.toList_inj.1 ?_); rw [hs]; simp; done)
        | (refine absurd (isPrefixOf_of_toList (pre := "$Box$") (s := c) ?_) (by simp [h1])
           rw [hs]; simp; done)
        | (refine absurd (isPrefixOf_of_toList (pre := "$Box.") (s := c) ?_) (by simp [h2])
           rw [hs]; simp)


/-- The name `c ++ t` of the tag (`t = "$Tag"`) or of a field constant (`t = "." ++ f`) of a
composite `c` without the prefix `Array$Tag` is no array tag name. -/
private theorem tag_free {c t : String} (h : "Array$Tag".isPrefixOf c = false)
    (ht : t = "$Tag" ∨ ∃ f : String, t = "." ++ f) : ¬ ∃ u, arrayTagName u = c ++ t := by
  rintro ⟨u, hu⟩
  have hl : "Array$Tag$".toList <+: c.toList ++ t.toList := by
    rw [← String.toList_append, ← hu]; simp [arrayTagName, String.toList_append]
  rcases prefix_cases hl with hP | ⟨hs, hle⟩
  · have : "Array$Tag".toList <+: c.toList :=
      (show "Array$Tag".toList <+: "Array$Tag$".toList by simp).trans hP
    rw [isPrefixOf_of_toList this] at h; cases h
  · generalize hn : c.toList.length = n at hs hle
    simp at hle
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> (try omega) <;>
      simp only [String.reduceToList, List.take_zero, String.toList_eq_nil_iff, Nat.zero_add,
        List.take_succ_cons, Char.isValue, Nat.reduceAdd, List.take_nil] at hs <;>
      rw [hs] at hl <;> rcases ht with rfl | ⟨f, rfl⟩ <;>
      simp [String.toList_append] at hl
    all_goals
      refine absurd (isPrefixOf_of_toList (pre := "Array$Tag") (s := c) ?_) (by simp [h])
      rw [hs]; simp

private theorem elems_free {c t : String} (h : "Array$elems".isPrefixOf c = false)
    (ht : t = "$Tag" ∨ ∃ f : String, t = "." ++ f) : ¬ ∃ u, elemsName u = c ++ t := by
  rintro ⟨u, hu⟩
  have hl : "Array$elems$".toList <+: c.toList ++ t.toList := by
    rw [← String.toList_append, ← hu]; simp [elemsName, String.toList_append]
  rcases prefix_cases hl with hP | ⟨hs, hle⟩
  · have : "Array$elems".toList <+: c.toList :=
      (show "Array$elems".toList <+: "Array$elems$".toList by simp).trans hP
    rw [isPrefixOf_of_toList this] at h; cases h
  · generalize hn : c.toList.length = n at hs hle
    simp at hle
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> (try omega) <;>
      simp only [String.reduceToList, List.take_zero, String.toList_eq_nil_iff, Nat.zero_add,
        List.take_succ_cons, Char.isValue, Nat.reduceAdd, List.take_nil] at hs <;>
      rw [hs] at hl <;> rcases ht with rfl | ⟨f, rfl⟩ <;>
      simp [String.toList_append] at hl
    all_goals
      refine absurd (isPrefixOf_of_toList (pre := "Array$elems") (s := c) ?_) (by simp [h])
      rw [hs]; simp

/-- What `boxNamesPass` checks of a program it accepts, for the theorem of `LowerDynamic`: the
program is its output, no composite, parent or constrained type is named `$Box` or `$Dynamic`,
and no composite has the prefix `$Box$`, `$Box.`, `Array$Tag` or `Array$elems`. -/
private theorem boxNamesPass_facts {Γ : UnorderedProgram} {q : Program}
    (h : boxNamesPass.run (.unordered Γ) = .ok q) :
    q = .unordered Γ ∧
    (∀ c ∈ Γ.composites, c.name ≠ LowerDynamic.boxTy ∧ c.name ≠ LowerDynamic.dynamicTy) ∧
    (∀ c ∈ Γ.composites, ∀ p ∈ c.extending,
      p ≠ LowerDynamic.boxTy ∧ p ≠ LowerDynamic.dynamicTy) ∧
    (∀ c ∈ Γ.constrained, c.name ≠ LowerDynamic.boxTy ∧ c.name ≠ LowerDynamic.dynamicTy) ∧
    ∀ c ∈ Γ.composites, "$Box$".isPrefixOf c.name = false ∧ "$Box.".isPrefixOf c.name = false ∧
      "Array$Tag".isPrefixOf c.name = false ∧ "Array$elems".isPrefixOf c.name = false := by
  simp only [boxNamesPass, Pass.onUnordered] at h
  split at h
  · cases h
  · cases h
  · cases h
  rename_i ht _ hc
  cases h
  have hty : ∀ n, n ∈ Γ.composites.map (·.name) ++ Γ.constrained.map (·.name) ++
      ProgramNames.used Γ → n ≠ LowerDynamic.boxTy ∧ n ≠ LowerDynamic.dynamicTy := by
    intro n hn
    have hm := List.find?_eq_none.1 ht n (by
      simp only [List.mem_append] at hn ⊢
      rcases hn with (hn | hn) | hn
      · exact .inl (.inl (.inl (.inl (.inl hn))))
      · exact .inl (.inl (.inl (.inl (.inr hn))))
      · exact .inl (.inr hn))
    constructor <;> intro e <;> simp [e] at hm
  refine ⟨rfl, fun c hc' => hty _ ?_, fun c hc' p hp => hty _ ?_, fun c hc' => hty _ ?_,
    fun c hc' => ?_⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hc'))
  · refine List.mem_append_right _ ?_
    simp only [ProgramNames.used, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inl (.inl (.inl ⟨c, hc', .inl hp⟩)))))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hc'))
  · simpa [and_assoc] using List.find?_eq_none.1 hc c hc'

/-- **What `boxNamesPass` establishes for `LowerDynamic`'s theorem**: a program it accepts is its
output and satisfies `LowerDynamic.BoxNamesFree` and `LowerDynamic.NamesFree` for `$Box` and
`$Dynamic`. -/
theorem boxNamesPass_ok {Γ : UnorderedProgram} {q : Program}
    (h : boxNamesPass.run (.unordered Γ) = .ok q) :
    q = .unordered Γ ∧ LowerDynamic.BoxNamesFree (Program.unordered Γ).ctx ∧
      LowerDynamic.NamesFree LowerDynamic.boxTy LowerDynamic.dynamicTy
        (Program.unordered Γ).ctx := by
  obtain ⟨hq, hcn, hpar, hcon, hpre⟩ := boxNamesPass_facts h
  have hop : ∀ c ∈ Γ.composites, ∀ t : String, (t = "$Tag" ∨ ∃ f : String, t = "." ++ f) →
      LowerDynamic.boxOp (c.name ++ t) = c.name ++ t := fun c hc t ht => by
    have h0 : c.name ≠ "$Box" := (hcn c hc).1
    unfold LowerDynamic.boxOp
    rw [box_free h0 (hpre c hc).1 (hpre c hc).2.1 ht (.inl rfl),
      box_free h0 (hpre c hc).1 (hpre c hc).2.1 ht (.inr rfl)]
    simp [tag_free (hpre c hc).2.2.1 ht, elems_free (hpre c hc).2.2.2 ht]
  refine ⟨hq, fun c hc => ⟨hop c hc _ (.inl rfl), fun fd _ => ?_⟩,
    ⟨hcn, hpar, hcon, ⟨?_, ?_⟩, LowerDynamic.box_reserved, by decide, by decide⟩⟩
  · have := hop c hc _ (.inr ⟨fd.name, rfl⟩)
    simp only [fieldConstName]
    rw [String.append_assoc]
    exact this
  · rw [String.startsWith_string_eq_false_iff]; simp [LowerDynamic.boxTy]
  · rw [String.startsWith_string_eq_false_iff]; simp [LowerDynamic.dynamicTy]

end

end Cortex
