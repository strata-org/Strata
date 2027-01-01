/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerDynamicRen
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.AST
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.LowerDynamic
import all Strata.Languages.Cortex.LowerDynamicProps
import all Strata.Languages.Cortex.LowerDynamicRen
import all Strata.DL.Lambda.Denote.LExprDenoteTyRename
import all Strata.DL.Lambda.LTy
import Strata.DL.Lambda.LExprTProps
import Strata.Languages.Core.InstWellFormedSemanticsEval
import Strata.Languages.Cortex.SemanticsProps
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory

/-! # The runs of the input of `LowerDynamic` simulated by the output's

The output of `LowerDynamic` reads back as its input (`ctx_readBack`). This file relates the two
programs' contexts (`CtxRen`), expressions and states, and proves that the functions the
relation reads of a context agree across them.

## Key definitions

- `BoxNamesFree`: no tag and no field constant of the input reads back as another operator.
- `CtxRen`: the facts about an input context and an output context the simulation reads.

## Key theorems

- `CtxRen.eraseMono`, `CtxRen.findField`, `CtxRen.findField'`: types and fields agree.
-/

namespace Cortex.LowerDynamic

open Imperative Lambda Cortex.Sem

public section

/-! ## Types without `$Dynamic` -/

/-- Erasing references introduces no type named other than `$Composite`. -/
theorem hasCon_eraseRefs (Γ : UnorderedProgram) {d : String} (hd : d ≠ "$Composite") :
    ∀ t : LMonoTy, t.hasCon d = false → (eraseRefs Γ t).hasCon d = false := by
  intro t
  induction t with
  | ftvar | bitvec => intro h; exact h
  | tcons n args ih =>
    intro h
    simp only [LMonoTy.hasCon, LMonoTy.hasCon.list_eq, Bool.or_eq_false_iff, List.any_eq_false,
      Bool.not_eq_true] at h
    simp only [eraseRefs]
    split
    · simp [compositeTy, LMonoTy.hasCon, LMonoTy.hasCon.list, Ne.symm hd]
    · simp only [LMonoTy.hasCon, LMonoTy.hasCon.list_eq, eraseRefsList_eq, Bool.or_eq_false_iff,
        List.any_eq_false, Bool.not_eq_true, List.mem_map, List.isEmpty_map]
      refine ⟨h.1, ?_⟩

      rintro _ ⟨u, hu, rfl⟩
      exact ih u hu (h.2 u hu)

/-- The base a constrained type reads as mentions no `d` when no constrained base does. -/
theorem hasCon_constrainedBase {cs : List ConstrainedDecl} {d : String}
    (hcs : ∀ k ∈ cs, ltyHasCon d k.base = false) :
    ∀ (fuel : Nat) (n : String) (u : LMonoTy), constrainedBase cs n fuel = some u →
      u.hasCon d = false := by
  intro fuel
  induction fuel with
  | zero => intro n u h; cases h
  | succ fuel ih =>
    intro n u h
    simp only [constrainedBase] at h
    split at h
    · cases h
    · rename_i c hc
      have hb := hcs c (List.mem_of_find?_eq_some hc)
      split at h
      · rename_i b _
        cases hr : constrainedBase cs b fuel with
        | none =>
          rw [hr] at h
          simp only [Option.orElse, Option.some.injEq] at h
          subst h
          simpa [ltyHasCon, *] using hb
        | some u' =>
          rw [hr] at h
          simp only [Option.orElse, Option.some.injEq] at h
          exact h ▸ ih b u' hr
      · rename_i t _
        simp only [Option.some.injEq] at h
        subst h
        simpa [ltyHasCon, *] using hb

/-- The value type of an array type mentions no `d` when no constrained base does and `d` is not
`Composite`. -/
theorem hasCon_arrayValueTy {cs : List ConstrainedDecl} {d : String} (hd : d ≠ "$Composite")
    (hcs : ∀ k ∈ cs, ltyHasCon d k.base = false) (t : LMonoTy) :
    (arrayValueTy cs t).hasCon d = false := by
  simp only [arrayValueTy]
  cases hb : constrainedBase cs (mangledName t) 32 with
  | none => simp [compositeTy, LMonoTy.hasCon, LMonoTy.hasCon.list, Ne.symm hd]
  | some u => exact hasCon_constrainedBase hcs 32 _ u hb

/-- The value type of a type that mentions no `d` mentions no `d` when no constrained base
does and `d` is not `$Composite`. -/
theorem hasCon_constrainedValueTy {cs : List ConstrainedDecl} {d : String} (hd : d ≠ "$Composite")
    (hcs : ∀ k ∈ cs, ltyHasCon d k.base = false) :
    ∀ t : LMonoTy, t.hasCon d = false → (constrainedValueTy cs t).hasCon d = false := by
  intro t
  induction t with
  | ftvar | bitvec => intro h; exact h
  | tcons n args ih =>
    intro h
    cases args with
    | nil =>
      simp only [constrainedValueTy]
      cases hb : constrainedBase cs n 32 with
      | none => exact h
      | some u =>
        simp only [Option.map_some, Option.getD_some]
        split
        · exact hasCon_arrayValueTy hd hcs u
        · exact hasCon_constrainedBase hcs 32 n u hb
    | cons x xs =>
      rw [constrainedValueTy_cons]
      split
      · exact hasCon_arrayValueTy hd hcs _
      · simp only [LMonoTy.hasCon, LMonoTy.hasCon.list_eq, Bool.or_eq_false_iff,
          List.any_eq_false, Bool.not_eq_true] at h ⊢
        refine ⟨by simp, ?_⟩
        simp only [List.mem_map]
        rintro _ ⟨u, hu, rfl⟩
        exact ih u hu (h.2 u hu)

/-- Erasing a type that mentions no `d` gives one that mentions no `d`, when no constrained
base does and `d` is not `$Composite`. -/
theorem hasCon_eraseMono {Γ : UnorderedProgram} {d : String} (hd : d ≠ "$Composite")
    (hcs : ∀ k ∈ Γ.constrained, ltyHasCon d k.base = false) {t : LMonoTy}
    (ht : t.hasCon d = false) : (eraseMono Γ t).hasCon d = false :=
  hasCon_eraseRefs Γ hd _ (hasCon_constrainedValueTy hd hcs t ht)

/-! ## The contexts -/

/-- No tag and no field constant of a composite of `Γ` has a name that reads back as another
operator (`boxOp`): none has the prefix `$Box$` or `$Box..` of a box operator. -/
@[expose] def BoxNamesFree (Γ : UnorderedProgram) : Prop :=
  ∀ c ∈ Γ.composites, boxOp s!"{c.name}$Tag" = s!"{c.name}$Tag" ∧
    ∀ fd ∈ c.fields, boxOp (fieldConstName ⟨c.name, fd.name⟩) = fieldConstName ⟨c.name, fd.name⟩

/-- The command `c` mentions no `$Dynamic` in its expressions and types. -/
@[expose] def IRDynFree (c : IRCmd) : Prop :=
  (∀ e ∈ LowerGlobals.cmdExprs c, Expr.hasCon dynamicTy e = false) ∧
    ∀ t ∈ cmdTys c, ltyHasCon dynamicTy t = false

/-- The body `b` mentions no `$Dynamic` in its commands and jumps. -/
@[expose] def BodyDynFree (b : Body) : Prop :=
  ∀ lb ∈ b.cfg.blocks, (∀ c ∈ lb.2.cmds, IRDynFree c) ∧
    ∀ e ∈ TransferCmd.guards lb.2.transfer, Expr.hasCon dynamicTy e = false

/-- The facts about an input context `Γ` and an output context `Γ'` that the simulation reads:
`Γ'` reads back as `Γ` with its metadata reset, `$Box` and `$Dynamic` are no type names of `Γ'`,
no tag and no field constant of `Γ` reads back as another operator, and no field type and no
constrained base of `Γ'` mentions `$Dynamic`. -/
structure CtxRen (Γ Γ' : UnorderedProgram) : Prop where
  /-- `Γ'` reads back as `Γ` with its metadata reset. -/
  readBack : sigCtx boxTy dynamicTy boxOp Γ' = sigCtx boxTy boxTy id Γ
  /-- `$Box` and `$Dynamic` are no type names of `Γ'`. -/
  names : NamesFree boxTy dynamicTy Γ'
  /-- No tag and no field constant of `Γ` reads back as another operator. -/
  boxNames : BoxNamesFree Γ
  /-- No field type of `Γ'` mentions `$Dynamic`. -/
  fieldsDyn : ∀ c ∈ Γ'.composites, ∀ fd ∈ c.fields, ltyHasCon dynamicTy fd.ty = false
  /-- No constrained base of `Γ'` mentions `$Dynamic`. -/
  constrainedDyn : ∀ k ∈ Γ'.constrained, ltyHasCon dynamicTy k.base = false
  /-- No constraint of `Γ'` mentions `$Dynamic`. -/
  constraintsDyn : ∀ k ∈ Γ'.constrained, k.constraint.hasCon dynamicTy = false
  /-- No constrained type of `Γ'` is named like a field type whose name the renaming changes. -/
  mangle : MangleStable boxTy dynamicTy Γ'
  /-- No procedure of `Γ'` mentions `$Dynamic` in its parameters' types, its contract or its
  body. -/
  procsDyn : ∀ p ∈ Γ'.procedures, (∀ xt ∈ p.inputs ++ p.outputs, ltyHasCon dynamicTy xt.2 = false) ∧
    (∀ pre ∈ p.requires, pre.cond.hasCon dynamicTy = false) ∧
    (∀ post ∈ p.ensures, post.cond.hasCon dynamicTy = false) ∧
    ∀ b, p.body = some b → BodyDynFree b
  /-- No global of `Γ'` has a type that mentions `$Dynamic`. -/
  globalsDyn : ∀ xt ∈ Γ'.globals, ltyHasCon dynamicTy xt.2 = false
  /-- Neither context has covariant arrays or parents of arrays, as no context of a program does
  (`Program.ctx`): an array type is a subtype of itself only. -/
  arraysPlain : Γ.covariantArrays = false ∧ Γ.arrayParents = [] ∧ Γ'.covariantArrays = false ∧
    Γ'.arrayParents = []
  /-- No component of a constrained type of `Γ'` mentions `$Box` or `$Dynamic`: the renaming
  does not change components. -/
  components : ∀ k ∈ Γ'.constrained, ∀ m, k.component = some m →
    m.hasCon boxTy = false ∧ m.hasCon dynamicTy = false
  /-- Every witness of a constrained type of `Γ'` reads back as itself and mentions no
  `$Dynamic`: the renaming does not change witnesses. -/
  witnesses : ∀ k ∈ Γ'.constrained, ∀ e, k.witness = some e →
    e.renSig boxTy dynamicTy boxOp = e ∧ e.hasCon dynamicTy = false
  /-- The renaming keeps the state-reading functions of `Γ'`, the names of their Core functions and
  their types, which mention no `$Dynamic`. -/
  stateFns : SfOpsKept boxOp Γ' ∧ SfTysKept boxTy dynamicTy Γ'

/-- A signature map keeps the names of the composites. -/
theorem sigCtx_compNames (a b : String) (on : String → String) (Γ : UnorderedProgram) :
    (sigCtx a b on Γ).composites.map (·.name) = Γ.composites.map (·.name) := by
  simp [sigCtx]

/-- A composite has one after a signature map with the same name and parents. -/
private theorem sigComp_mem {a b : String} {on : String → String} {Γ : UnorderedProgram}
    {c : CompositeDecl} (hc : c ∈ Γ.composites) :
    ∃ c' ∈ (sigCtx a b on Γ).composites, c'.name = c.name ∧ c'.extending = c.extending :=
  ⟨_, List.mem_map_of_mem hc, rfl, rfl⟩

/-- A constrained type has one after a signature map with the same name. -/
private theorem sigCon_mem {a b : String} {on : String → String} {Γ : UnorderedProgram}
    {k : ConstrainedDecl} (hk : k ∈ Γ.constrained) :
    ∃ k' ∈ (sigCtx a b on Γ).constrained, k'.name = k.name :=
  ⟨_, List.mem_map_of_mem hk, rfl⟩

/-- A signature map keeps the names of the composites, of their parents and of the constrained
types, so it keeps `NamesFree`. -/
theorem namesFree_sigCtx {a b c d : String} {on : String → String} {Γ : UnorderedProgram}
    (h : NamesFree c d (sigCtx a b on Γ)) : NamesFree c d Γ where
  composites x hx := by
    obtain ⟨y, hy, hn, -⟩ := sigComp_mem (a := a) (b := b) (on := on) hx
    exact hn ▸ h.composites y hy
  parents x hx := by
    obtain ⟨y, hy, -, he⟩ := sigComp_mem (a := a) (b := b) (on := on) hx
    exact he ▸ h.parents y hy
  constrained x hx := by
    obtain ⟨y, hy, hn⟩ := sigCon_mem (a := a) (b := b) (on := on) hx
    exact hn ▸ h.constrained y hy
  any := h.any
  reserved := h.reserved
  api := h.api
  refSort := h.refSort

/-- `NamesFree` is kept by a signature map. -/
theorem sigCtx_namesFree {a b c d : String} {on : String → String} {Γ : UnorderedProgram}
    (h : NamesFree c d Γ) : NamesFree c d (sigCtx a b on Γ) where
  composites x hx := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact h.composites y hy
  parents x hx := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact h.parents y hy
  constrained x hx := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact h.constrained y hy
  any := h.any
  reserved := h.reserved
  api := h.api
  refSort := h.refSort

namespace CtxRen

variable {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ')
include hc

/-- `$Box` and `$Dynamic` are no type names of the input. -/
theorem names₀ : NamesFree boxTy dynamicTy Γ :=
  namesFree_sigCtx (hc.readBack ▸ sigCtx_namesFree hc.names)

/-- `$Box` is no type name of the input. -/
theorem namesId : NamesFree boxTy boxTy Γ where
  composites x hx := ⟨(hc.names₀.composites x hx).1, (hc.names₀.composites x hx).1⟩
  parents x hx p hp := ⟨(hc.names₀.parents x hx p hp).1, (hc.names₀.parents x hx p hp).1⟩
  constrained x hx := ⟨(hc.names₀.constrained x hx).1, (hc.names₀.constrained x hx).1⟩
  any := ⟨hc.names₀.any.1, hc.names₀.any.1⟩
  reserved := ⟨hc.names₀.reserved.1, hc.names₀.reserved.1⟩
  api := ⟨hc.names₀.api.1, hc.names₀.api.1⟩
  refSort := ⟨hc.names₀.refSort.1, hc.names₀.refSort.1⟩

/-- The composites of the contexts have the same names. -/
theorem compNames : Γ'.composites.map (·.name) = Γ.composites.map (·.name) := by
  rw [← sigCtx_compNames boxTy dynamicTy boxOp Γ', hc.readBack, sigCtx_compNames]

/-- The names of the types of `Γ'` that the relation's checks read are stable under the
renaming back (`SigStable`): their types mention no `$Dynamic` (`MangleStable`). -/
theorem sigStable : SigStable boxTy dynamicTy Γ' where
  bases k hk vs s hb := hc.mangle s (by have := hc.constrainedDyn k hk; rw [hb] at this; exact this)
  procs p hp xt hxt s hs :=
    hc.mangle s (by have := (hc.procsDyn p hp).1 xt hxt; rw [hs] at this; exact this)

/-- Erasing a type of the output that mentions no `$Dynamic`, renamed back, is erasing the
renamed type in the input. -/
theorem eraseMono {t : LMonoTy} (ht : t.hasCon dynamicTy = false) :
    Sem.eraseMono Γ (t.renCon boxTy dynamicTy) = (Sem.eraseMono Γ' t).renCon boxTy dynamicTy := by
  have h1 := eraseMono_sig boxOp hc.names hc.mangle hc.sigStable t ht
  have h2 := eraseMono_self (b := boxTy) id hc.namesId (t.renCon boxTy dynamicTy)
  simp only [sigTy] at h1
  rw [← h1, hc.readBack, h2]

end CtxRen

/-- A field a context finds is a field of one of its composites, of the field's owner. -/
theorem mem_of_findField {Γ : UnorderedProgram} {r : FieldRef} {d : FieldDecl}
    (h : Γ.findField? r = some d) :
    ∃ c ∈ Γ.composites, c.name = r.owner ∧ d ∈ c.fields ∧ d.name = r.field := by
  simp only [UnorderedProgram.findField?, UnorderedProgram.findComposite?,
    Option.bind_eq_some_iff] at h
  obtain ⟨c, hc, hd⟩ := h
  exact ⟨c, List.mem_of_find?_eq_some hc, by simpa using List.find?_some hc,
    List.mem_of_find?_eq_some hd, by simpa using List.find?_some hd⟩

/-- The erased type of a field is its declared type erased. -/
theorem fieldMonoTy_eq (Γ : UnorderedProgram) (d : FieldDecl) :
    fieldMonoTy Γ d = Sem.eraseMono Γ (fieldDeclTy d) := by
  rcases d with ⟨n, ⟨vs, t⟩⟩; rfl

namespace CtxRen

variable {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ')
include hc

/-- A field of the output and the field of the input it reads back as. -/
private theorem field_facts {r : FieldRef} {d d' : FieldDecl} (h' : Γ'.findField? r = some d')
    (h : Γ.findField? r = some d) (he : sigField boxTy dynamicTy d' = sigField boxTy boxTy d) :
    fieldMonoTy Γ d = (fieldMonoTy Γ' d').renCon boxTy dynamicTy ∧
      (fieldMonoTy Γ' d').hasCon dynamicTy = false ∧
      boxOp (fieldConstName r) = fieldConstName r := by
  have ht := congrArg fieldDeclTy he
  simp only [fieldDeclTy_sig, sigTy, LMonoTy.renCon_self] at ht
  have hdyn : (fieldDeclTy d').hasCon dynamicTy = false := by
    obtain ⟨c', hc', -, hd', -⟩ := mem_of_findField h'
    have := hc.fieldsDyn c' hc' d' hd'
    rcases d' with ⟨n, ⟨vs, t⟩⟩
    exact this
  refine ⟨by rw [fieldMonoTy_eq, fieldMonoTy_eq, ← ht, hc.eraseMono hdyn], ?_, ?_⟩
  · rw [fieldMonoTy_eq]
    exact hasCon_eraseMono (by decide) hc.constrainedDyn hdyn
  · obtain ⟨c, hcm, hn, hd, hdn⟩ := mem_of_findField h
    obtain ⟨-, hf⟩ := hc.boxNames c hcm
    have := hf d hd
    rw [hn, hdn] at this
    exact this

/-- The fields of the contexts, read back. -/
private theorem findField_map (r : FieldRef) :
    (Γ'.findField? r).map (sigField boxTy dynamicTy) =
      (Γ.findField? r).map (sigField boxTy boxTy) := by
  rw [← findField_sig boxTy dynamicTy boxOp Γ' r, hc.readBack, findField_sig]

/-- **A field of the output is one of the input**, whose erased type is the output's renamed
back, and whose constant reads back as itself. -/
theorem findField' {r : FieldRef} {d' : FieldDecl} (h' : Γ'.findField? r = some d') :
    ∃ d, Γ.findField? r = some d ∧ fieldMonoTy Γ d = (fieldMonoTy Γ' d').renCon boxTy dynamicTy ∧
      (fieldMonoTy Γ' d').hasCon dynamicTy = false ∧
      boxOp (fieldConstName r) = fieldConstName r := by
  have hm := hc.findField_map r
  rw [h'] at hm
  cases h : Γ.findField? r with
  | none => rw [h] at hm; cases hm
  | some d =>
    rw [h] at hm
    exact ⟨d, rfl, hc.field_facts h' h (Option.some.inj hm)⟩

/-- The declared type of a field of the input is that of the output's field renamed back, which
mentions no `$Dynamic`. -/
theorem findField_declTy {r : FieldRef} {d d' : FieldDecl} (h : Γ.findField? r = some d)
    (h' : Γ'.findField? r = some d') :
    fieldDeclTy d = (fieldDeclTy d').renCon boxTy dynamicTy ∧
      (fieldDeclTy d').hasCon dynamicTy = false := by
  have hm := hc.findField_map r
  rw [h, h'] at hm
  have ht := congrArg fieldDeclTy (Option.some.inj hm)
  simp only [fieldDeclTy_sig, sigTy, LMonoTy.renCon_self] at ht
  refine ⟨ht.symm, ?_⟩
  obtain ⟨c', hc', -, hd', -⟩ := mem_of_findField h'
  have := hc.fieldsDyn c' hc' d' hd'
  rcases d' with ⟨n, ⟨vs, t⟩⟩
  exact this

/-- **A field of the input is one of the output**, whose erased type renamed back is the
input's, and whose constant reads back as itself. -/
theorem findField {r : FieldRef} {d : FieldDecl} (h : Γ.findField? r = some d) :
    ∃ d', Γ'.findField? r = some d' ∧ fieldMonoTy Γ d = (fieldMonoTy Γ' d').renCon boxTy dynamicTy ∧
      (fieldMonoTy Γ' d').hasCon dynamicTy = false ∧
      boxOp (fieldConstName r) = fieldConstName r := by
  have hm := hc.findField_map r
  rw [h] at hm
  cases h' : Γ'.findField? r with
  | none => rw [h'] at hm; cases hm
  | some d' =>
    rw [h'] at hm
    exact ⟨d', rfl, hc.field_facts h' h (Option.some.inj hm)⟩

end CtxRen

/-! ## The functions of the contexts that read only names -/

section Shape

variable (a b : String) (on : String → String) (X : UnorderedProgram)

/-- A signature map keeps the ancestors of a composite. -/
theorem ancestors_sig : (sigCtx a b on X).ancestors = X.ancestors := by
  funext n
  have hl : (sigCtx a b on X).composites.length = X.composites.length := by simp [sigCtx]
  have hg : ∀ fuel l s, UnorderedProgram.ancestors.go (sigCtx a b on X) fuel l s =
      UnorderedProgram.ancestors.go X fuel l s := by
    intro fuel
    induction fuel with
    | zero => intro l s; rfl
    | succ fuel ih =>
      intro l s
      cases l with
      | nil => rfl
      | cons x xs => simp only [UnorderedProgram.ancestors.go, parents_sig, ih]
  simp only [UnorderedProgram.ancestors, hl, hg, parents_sig]

/-- A signature map keeps the procedures of each name. -/
theorem findProcedure_isSome_sig (n : ProcName) :
    ((sigCtx a b on X).findProcedure? n).isSome = (X.findProcedure? n).isSome := by
  rw [findProcedure_sig, Option.isSome_map]

/-- A signature map keeps the overriders of a method. -/
theorem overriders_sig : (sigCtx a b on X).overriders = X.overriders := by
  funext owner m
  simp only [UnorderedProgram.overriders, ancestors_sig, findProcedure_isSome_sig]
  simp only [sigCtx, List.filter_map, List.map_map]
  rfl

/-- A signature map keeps the targets of a virtual call. -/
theorem dispatchTargets_sig : (sigCtx a b on X).dispatchTargets = X.dispatchTargets := by
  funext owner m
  simp only [UnorderedProgram.dispatchTargets, ancestors_sig, overriders_sig, isSubtype_sig]
  simp only [sigCtx, List.filterMap_map]
  rfl

/-- A signature map keeps the dispatch of a virtual call on a composite. -/
theorem dispatch_sig (owner : TypeName) (m : String) (n : TypeName) :
    (sigCtx a b on X).dispatch owner m (.tcons n []) = X.dispatch owner m (.tcons n []) := by
  simp only [UnorderedProgram.dispatch, dispatchTargets_sig, isSubtypeTy_tcon_sig]

/-- A signature map keeps the handler of an exception of a composite. -/
theorem handlerFor_sig (bd : Body) (l : Label) (n : TypeName) :
    bd.handlerFor? (sigCtx a b on X) l (.tcons n []) = bd.handlerFor? X l (.tcons n []) := by
  simp only [Body.handlerFor?, Handler.catches, isSubtypeTy_tcon_sig]

end Shape

namespace CtxRen

variable {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ')
include hc

/-- A function of the contexts that a signature map keeps agrees on them. -/
private theorem shape {α : Type _} (F : UnorderedProgram → α)
    (hF : ∀ a b on X, F (sigCtx a b on X) = F X) : F Γ' = F Γ := by
  rw [← hF boxTy dynamicTy boxOp Γ', hc.readBack, hF]

/-- The contexts have the same subtype relation of composites. -/
theorem isSubtype : Γ'.isSubtype = Γ.isSubtype :=
  hc.shape UnorderedProgram.isSubtype fun a b on X => isSubtype_sig a b on X

/-- The contexts agree on subtyping from a type without arguments. -/
theorem isSubtypeTy_tcon (n : TypeName) (t : LMonoTy) :
    Γ'.isSubtypeTy (.tcons n []) t = Γ.isSubtypeTy (.tcons n []) t :=
  hc.shape (fun X => X.isSubtypeTy (.tcons n []) t) fun a b on X =>
    isSubtypeTy_tcon_sig a b on X n t

/-- The contexts dispatch a virtual call on a composite alike. -/
theorem dispatch (owner : TypeName) (m : String) (n : TypeName) :
    Γ'.dispatch owner m (.tcons n []) = Γ.dispatch owner m (.tcons n []) :=
  hc.shape (fun X => X.dispatch owner m (.tcons n [])) fun a b on X =>
    dispatch_sig a b on X owner m n

/-- The contexts give an exception of a composite the same handler. -/
theorem handlerFor (bd : Body) (l : Label) (n : TypeName) :
    bd.handlerFor? Γ' l (.tcons n []) = bd.handlerFor? Γ l (.tcons n []) :=
  hc.shape (fun X => bd.handlerFor? X l (.tcons n [])) fun a b on X =>
    handlerFor_sig a b on X bd l n

/-- The contexts have composites of the same names. -/
theorem findComposite_isSome (n : TypeName) :
    (Γ'.findComposite? n).isSome = (Γ.findComposite? n).isSome :=
  hc.shape (fun X => (X.findComposite? n).isSome) fun a b on X => by
    rw [findComposite_sig, Option.isSome_map]

/-- The procedures of the contexts read back alike. -/
theorem findProcedure (n : ProcName) :
    (Γ'.findProcedure? n).map (sigProc boxTy dynamicTy boxOp) =
      (Γ.findProcedure? n).map (sigProc boxTy boxTy id) := by
  rw [← findProcedure_sig, hc.readBack, findProcedure_sig]

/-- The contexts give values related by the renaming the same class. -/
theorem semDynType {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f') {v v' : SemValue}
    (hv : ValRen boxTy dynamicTy f.model.tcInterp v v') :
    Sem.semDynType Γ' f' v' = Sem.semDynType Γ f v :=
  semDynType_ren hf hc.compNames (fun c h => (hc.boxNames c h).1) hv

end CtxRen

/-! ## Expressions -/

/-- An application of a Core term that mentions no constructor `d` to arguments that mention none
mentions none. -/
theorem hasCon_mkAppC {d : String} {g : CExpr} (hg : g.hasCon d = false) {es : List CExpr}
    (he : ∀ e ∈ es, e.hasCon d = false) : (LExpr.mkApp Core.coreLoc g es).hasCon d = false := by
  induction es generalizing g with
  | nil => exact hg
  | cons x xs ih =>
    exact ih (by simp [LExpr.hasCon, hg, he x (.head _)]) (fun e h => he e (.tail _ h))

/-- The guard of a quantifier body (`guardObj`) mentions no `$Dynamic` when its heap, its object
and its body mention none. -/
theorem hasCon_guardObj_dyn (Γ : UnorderedProgram) (ty : Option LMonoTy) (k : QuantifierKind)
    {h o b : CExpr} (hh : h.hasCon dynamicTy = false) (ho : o.hasCon dynamicTy = false)
    (hb : b.hasCon dynamicTy = false) : (guardObj Γ ty k h o b).hasCon dynamicTy = false := by
  have hB : ∀ n (x y : CExpr), x.hasCon dynamicTy = false → y.hasCon dynamicTy = false →
      (boolOpT n x y).hasCon dynamicTy = false := fun n x y hx hy => by
    simp only [dynamicTy] at hx hy
    simp [boolOpT, LExpr.hasCon, hx, hy, LMonoTy.arrow, LMonoTy.bool, LMonoTy.hasCon,
      LMonoTy.hasCon.list, dynamicTy]
  have hor : ∀ (es : List CExpr) (e : CExpr), e.hasCon dynamicTy = false →
      (∀ x ∈ es, x.hasCon dynamicTy = false) →
      (es.foldl (boolOpT "Bool.Or") e).hasCon dynamicTy = false := by
    intro es; induction es with
    | nil => intro e he _; exact he
    | cons x es ih =>
      intro e he hx
      exact ih _ (hB _ _ _ he (hx x (.head _))) fun y hy => hx y (.tail _ hy)
  have heq : ∀ n, (LExpr.eq Core.coreLoc (tagOfT o) (tagNameT n) : CExpr).hasCon dynamicTy =
      false := fun n => by
    simp only [dynamicTy] at ho
    simp [LExpr.hasCon, tagOfT, tagNameT, apiCall, LExpr.mkApp, ho, tagTy, compositeTy,
      LMonoTy.arrow, LMonoTy.hasCon, LMonoTy.hasCon.list, dynamicTy]
  have htag : ∀ ns, (tagInT o ns).hasCon dynamicTy = false := by
    intro ns; cases ns with
    | nil => simp [tagInT, LExpr.hasCon, LConst.hasCon]
    | cons n ns =>
      simp only [tagInT, List.map_cons]
      exact hor _ _ (heq n) fun x hx => by obtain ⟨n', -, rfl⟩ := List.mem_map.1 hx; exact heq n'
  have hal : (allocatedT h o).hasCon dynamicTy = false := by
    simp only [dynamicTy] at hh ho
    simp [allocatedT, apiCall, LExpr.mkApp, LExpr.hasCon, hh, ho, heapTy, compositeTy,
      LMonoTy.arrow, LMonoTy.bool, LMonoTy.hasCon, LMonoTy.hasCon.list, dynamicTy]
  unfold guardObj
  split
  · cases k <;> exact hB _ _ _ (hB _ _ _ hal (htag _)) hb
  · exact hb

/-! ## Constraints and ranges that mention no `$Dynamic` -/


/-- Closing a variable keeps a Core term free of the type `d`. -/
theorem hasCon_varClose {d : String} (k : Nat) (x : IdentT LMonoTy Unit) (e : CExpr)
    (h : e.hasCon d = false) : (LExpr.varClose k x e).hasCon d = false := by
  induction e generalizing k with
  | read m y ty =>
    unfold LExpr.varClose
    split <;> (try split) <;> simp_all [LExpr.hasCon]
  | _ => simp_all [LExpr.varClose, LExpr.hasCon]

/-- A tag test of an object that mentions no `$Dynamic` mentions none. -/
theorem hasCon_tagInT_dyn {o : CExpr} (ho : o.hasCon dynamicTy = false) (ns : List String) :
    (tagInT o ns).hasCon dynamicTy = false := by
  have hB : ∀ n (x y : CExpr), x.hasCon dynamicTy = false → y.hasCon dynamicTy = false →
      (boolOpT n x y).hasCon dynamicTy = false := fun n x y hx hy => by
    simp only [dynamicTy] at hx hy
    simp [boolOpT, LExpr.hasCon, hx, hy, LMonoTy.arrow, LMonoTy.bool, LMonoTy.hasCon,
      LMonoTy.hasCon.list, dynamicTy]
  have hor : ∀ (es : List CExpr) (e : CExpr), e.hasCon dynamicTy = false →
      (∀ x ∈ es, x.hasCon dynamicTy = false) →
      (es.foldl (boolOpT "Bool.Or") e).hasCon dynamicTy = false := by
    intro es; induction es with
    | nil => intro e he _; exact he
    | cons x es ih =>
      intro e he hx
      exact ih _ (hB _ _ _ he (hx x (.head _))) fun y hy => hx y (.tail _ hy)
  have heq : ∀ n, (LExpr.eq Core.coreLoc (tagOfT o) (tagNameT n) : CExpr).hasCon dynamicTy =
      false := fun n => by
    simp only [dynamicTy] at ho
    simp [LExpr.hasCon, tagOfT, tagNameT, apiCall, LExpr.mkApp, ho, tagTy, compositeTy,
      LMonoTy.arrow, LMonoTy.hasCon, LMonoTy.hasCon.list, dynamicTy]
  cases ns with
  | nil => simp [tagInT, LExpr.hasCon, LConst.hasCon]
  | cons n ns =>
    simp only [tagInT, List.map_cons]
    exact hor _ _ (heq n) fun x hx => by obtain ⟨n', -, rfl⟩ := List.mem_map.1 hx; exact heq n'

/-- The renaming of the operators keeps those of the range of a nullable binder. -/
theorem nullOpsKept_boxOp : NullOpsKept boxOp :=
  ⟨boxOp_eq_self_of_not_mem (by decide), boxOp_eq_self_of_not_mem (by decide)⟩

/-- The erasure of a call of a state-reading function (`StateFunc.callT`) mentions no `$Dynamic`, in
a context whose constrained bases and types of state-reading functions mention none. -/
theorem hasCon_callT {Γ : UnorderedProgram}
    (hsf : SfTysKept boxTy dynamicTy Γ)
    (hcs : ∀ k ∈ Γ.constrained, ltyHasCon dynamicTy k.base = false)
    {f : StateFunc} (hm : f ∈ Γ.stateFunctions) (s : StateLabel) :
    (f.callT Γ s).hasCon dynamicTy = false := by
  have he : ∀ t ∈ sfTys f, (eraseMono Γ t).hasCon dynamicTy = false := fun t ht =>
    hasCon_eraseMono (by decide) hcs (hsf f hm t ht).2
  have harr : ∀ ts : List LMonoTy, (∀ t ∈ ts, t.hasCon dynamicTy = false) →
      ((eraseMono Γ f.output).mkArrow' ts).hasCon dynamicTy = false := by
    intro ts hts
    induction ts with
    | nil => exact he _ (List.mem_cons_self ..)
    | cons x xs ih =>
      simp [LMonoTy.arrow, LMonoTy.hasCon, LMonoTy.hasCon.list, hts x (.head _),
        ih fun t ht => hts t (.tail _ ht)]
  refine hasCon_mkAppC ?_ fun e he => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 he; rfl
  refine harr _ fun t ht => ?_
  simp only [StateFunc.formals, List.map_cons, List.map_map, List.mem_cons, List.mem_map,
    Function.comp_def] at ht
  rcases ht with rfl | ⟨⟨x, u⟩, hx, rfl⟩
  · simp [heapTy, LMonoTy.hasCon, LMonoTy.hasCon.list, dynamicTy]
  · exact he u (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := (·.2)) hx))

/-- A Boolean operator applied to terms that mention no `$Dynamic` (`boolOpT`) mentions none. -/
theorem hasCon_boolOpT_dyn (n : String) {x y : CExpr} (hx : x.hasCon dynamicTy = false)
    (hy : y.hasCon dynamicTy = false) : (boolOpT n x y).hasCon dynamicTy = false := by
  simp only [dynamicTy] at hx hy
  simp [boolOpT, LExpr.hasCon, hx, hy, LMonoTy.arrow, LMonoTy.bool, LMonoTy.hasCon,
    LMonoTy.hasCon.list, dynamicTy]

/-- The constraint part of a range (`conPart`) mentions no `$Dynamic` when the constraint and the
term of the heap mention none. -/
theorem hasCon_conPart_dyn {g h r : CExpr} (hg : g.hasCon dynamicTy = false)
    (hh : h.hasCon dynamicTy = false) (hr : conPart g h = some r) :
    r.hasCon dynamicTy = false := by
  unfold conPart at hr
  split at hr
  · simp only [Option.some.injEq] at hr
    subst hr
    exact hasCon_varClose _ _ _ hg
  · split at hr
    · simp only [Option.some.injEq] at hr
      subst hr
      have hv := hasCon_varClose 0 (heapIdent, none)
        (LExpr.varClose 1 (⟨quantRangeVar, ()⟩, none) g)
        (hasCon_varClose 1 (⟨quantRangeVar, ()⟩, none) g hg)
      simp only [dynamicTy] at hv hh
      simp [heapAbs, LExpr.hasCon, hv, hh, heapTy, LMonoTy.hasCon, LMonoTy.hasCon.list, dynamicTy]
    · cases hr

/-- The range of a quantifier binder with the heap read as a term (`rangeWith`) mentions no
`$Dynamic` when the term of the heap and the constraint parts `P` mention none. -/
theorem hasCon_rangeWith_dyn {Γ : UnorderedProgram} {P : String → Option CExpr}
    (hP : ∀ c g, P c = some g → g.hasCon dynamicTy = false)
    {ty : Option LMonoTy} {h g : CExpr} (hh : h.hasCon dynamicTy = false)
    (hr : rangeWith Γ P ty h = some g) : g.hasCon dynamicTy = false := by
  unfold rangeWith at hr
  split at hr
  · cases hr
  split at hr
  · rename_i c args
    split at hr
    · simp only [Option.some.injEq] at hr
      subst hr
      simp only [dynamicTy] at hh
      split <;> simp [nullRangeT, boolOpT, nullableName, isNullT, nullableValueT, allocatedT,
        apiCall, LExpr.mkApp, LExpr.hasCon, dynamicTy, hh,
        LMonoTy.hasCon, LMonoTy.hasCon.list, compositeTy, heapTy, LMonoTy.arrow, LMonoTy.bool] <;>
        rfl
    · split at hr
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
        obtain ⟨g1, hg1, g2, hg2, hr⟩ := hr
        have h1 := hasCon_conPart_dyn (hP _ g1 hg1) hh hg2
        split at hr
        · simp only [Option.some.injEq] at hr
          subst hr
          refine hasCon_boolOpT_dyn _ (hasCon_boolOpT_dyn _ ?_ ?_) h1
          · simp only [dynamicTy] at hh
            simp [allocatedT, apiCall, LExpr.mkApp, LExpr.hasCon, heapTy, compositeTy, hh,
              LMonoTy.arrow, LMonoTy.bool, LMonoTy.hasCon, LMonoTy.hasCon.list, dynamicTy]
          · exact hasCon_tagInT_dyn rfl _
        · simp only [Option.some.injEq] at hr
          subst hr
          exact h1
      · simp at hr
  · simp at hr

/-- The guard of the body of a quantifier inside a constraint (`innerGuard`) mentions no
`$Dynamic` when the body and the range of the binder type mention none. -/
theorem hasCon_innerGuard_dyn {Γ : UnorderedProgram} {R : Option LMonoTy → Option CExpr}
    {ty : Option LMonoTy} {k : QuantifierKind} {body z : CExpr}
    (hR : ∀ g, R ty = some g → g.hasCon dynamicTy = false)
    (hb : body.hasCon dynamicTy = false) (h : innerGuard Γ R ty k body = some z) :
    z.hasCon dynamicTy = false := by
  unfold innerGuard at h
  split at h
  · cases h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact hasCon_guardObj_dyn _ _ _ (by simp [rangeHeap, LExpr.hasCon]) (by simp [LExpr.hasCon]) hb
  split at h
  · split at h
    · rename_i g hg
      simp only [Option.some.injEq] at h
      subst h
      cases k <;> exact hasCon_boolOpT_dyn _ (hR g hg) hb
    · cases h
  · simp only [Option.some.injEq] at h
    subst h
    exact hb

mutual
/-- The Core term of a constraint with given ranges (`LocExpr.lowerRangeWith`) that mentions no
`$Dynamic` mentions none, in a context whose constrained bases, field types and types of
state-reading functions mention none, when the ranges `R` mention none. -/
theorem hasCon_lowerRangeWith {Γ : UnorderedProgram}
    (hsf : SfTysKept boxTy dynamicTy Γ)
    (hcs : ∀ k ∈ Γ.constrained, ltyHasCon dynamicTy k.base = false)
    (hfd : ∀ r d, Γ.findField? r = some d → (fieldDeclTy d).hasCon dynamicTy = false)
    {R : Option LMonoTy → Option CExpr} (hR : ∀ ty g, R ty = some g → g.hasCon dynamicTy = false) :
    ∀ {e : Expr} {g : CExpr}, LocExpr.lowerRangeWith Γ R e = some g →
      e.hasCon dynamicTy = false → g.hasCon dynamicTy = false
  | .const .., _, h, he | .bvar .., _, h, he => by
    simp only [LocExpr.lowerRangeWith, Option.some.injEq] at h; subst h
    simp_all [LExpr.hasCon, Expr.hasCon]
  | .op _ o ty, _, h, he => by
    simp only [LocExpr.lowerRangeWith, Option.some.injEq] at h; subst h
    cases hf : Γ.findStateFunc? o.name with
    | some f => exact hasCon_callT hsf hcs (List.mem_of_find?_eq_some hf) _
    | none =>
      cases ty <;> simp_all [Expr.hasCon, LExpr.hasCon,
        hasCon_eraseMono (d := dynamicTy) (by decide) hcs]
  | .read m l _, _, h, he => by
    simp only [LocExpr.lowerRangeWith] at h
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at he
    exact hasCon_lowerRangeWith_read hsf hcs hfd hR m l h he.2
  | .abs _ _ ty e, _, h, he => by
    simp only [LocExpr.lowerRangeWith, Option.map_eq_some_iff] at h
    obtain ⟨g, hg, rfl⟩ := h
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at he
    have := hasCon_lowerRangeWith hsf hcs hfd hR hg he.2
    cases ty <;> simp_all [LExpr.hasCon, hasCon_eraseMono (d := dynamicTy) (by decide) hcs]
  | .quant _ _ _ ty tr e, _, h, he => by
    simp only [LocExpr.lowerRangeWith, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨g1, h1, g2, h2, g3, h3, rfl⟩ := h
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at he
    have e1 := hasCon_lowerRangeWith hsf hcs hfd hR h1 he.1.2
    have e3 := hasCon_innerGuard_dyn (hR ty) (hasCon_lowerRangeWith hsf hcs hfd hR h2 he.2) h3
    cases ty <;> simp_all [LExpr.hasCon, hasCon_eraseMono (d := dynamicTy) (by decide) hcs]
  | .app _ f x, _, h, he | .eq _ f x, _, h, he => by
    simp only [LocExpr.lowerRangeWith, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨g1, h1, g2, h2, rfl⟩ := h
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at he
    simp [LExpr.hasCon, hasCon_lowerRangeWith hsf hcs hfd hR h1 he.1,
      hasCon_lowerRangeWith hsf hcs hfd hR h2 he.2]
  | .ite _ c t e, _, h, he => by
    simp only [LocExpr.lowerRangeWith, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨g1, h1, g2, h2, g3, h3, rfl⟩ := h
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at he
    simp [LExpr.hasCon, hasCon_lowerRangeWith hsf hcs hfd hR h1 he.1.1,
      hasCon_lowerRangeWith hsf hcs hfd hR h2 he.1.2, hasCon_lowerRangeWith hsf hcs hfd hR h3 he.2]
/-- `hasCon_lowerRangeWith` for the read of a location. -/
theorem hasCon_lowerRangeWith_read {Γ : UnorderedProgram}
    (hsf : SfTysKept boxTy dynamicTy Γ)
    (hcs : ∀ k ∈ Γ.constrained, ltyHasCon dynamicTy k.base = false)
    (hfd : ∀ r d, Γ.findField? r = some d → (fieldDeclTy d).hasCon dynamicTy = false)
    {R : Option LMonoTy → Option CExpr} (hR : ∀ ty g, R ty = some g → g.hasCon dynamicTy = false)
    (m : Core.ExpressionMetadata) :
    ∀ (l : Location) {g : CExpr}, Location.lowerRangeWith Γ R m l = some g →
      Location.hasCon dynamicTy l = false → g.hasCon dynamicTy = false
  | .var _, _, h, _ => by
    simp only [Location.lowerRangeWith, Option.some.injEq] at h; subst h
    simp [LExpr.hasCon]
  | .field r f, _, h, he => by
    simp only [Location.hasCon] at he
    simp only [Location.lowerRangeWith, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨d, hd, g1, h1, rfl⟩ := h
    have hr := hasCon_lowerRangeWith hsf hcs hfd hR h1 he
    have ht : (fieldMonoTy Γ d).hasCon dynamicTy = false := by
      rw [fieldMonoTy_eq]; exact hasCon_eraseMono (by decide) hcs (hfd _ _ hd)
    simp only [dynamicTy] at ht hr
    simp [LExpr.hasCon, readT, apiCall, LExpr.mkApp, fieldConst, fieldTy, heapTy, compositeTy,
      rangeHeap, LMonoTy.hasCon, LMonoTy.hasCon.list, LMonoTy.arrow, dynamicTy, ht, hr]
  | .elem .., _, h, _ | .stateAt .., _, h, _ => by simp [Location.lowerRangeWith] at h
end

/-- The Core term of a constraint at a fuel (`LocExpr.lowerRangeF`) that mentions no `$Dynamic`
mentions none, in a context whose constrained bases, constraints and types of state-reading
functions mention none. -/
theorem hasCon_lowerRangeF {Γ : UnorderedProgram}
    (hsf : SfTysKept boxTy dynamicTy Γ)
    (hcs : ∀ k ∈ Γ.constrained, ltyHasCon dynamicTy k.base = false)
    (hcc : ∀ k ∈ Γ.constrained, k.constraint.hasCon dynamicTy = false)
    (hfd : ∀ r d, Γ.findField? r = some d → (fieldDeclTy d).hasCon dynamicTy = false) :
    ∀ fuel {e : Expr} {g : CExpr}, LocExpr.lowerRangeF Γ fuel e = some g →
      e.hasCon dynamicTy = false → g.hasCon dynamicTy = false
  | 0, _, _, h, he => hasCon_lowerRangeWith hsf hcs hfd (fun _ _ h => by cases h) h he
  | fuel + 1, _, _, h, he => by
    simp only [LocExpr.lowerRangeF] at h
    refine hasCon_lowerRangeWith hsf hcs hfd (fun ty g hg => ?_) h he
    refine hasCon_rangeWith_dyn (fun c q hq => ?_) (by simp [LExpr.hasCon]) hg
    simp only [predRangeWith, bind, Option.bind_eq_some_iff] at hq
    obtain ⟨gs, hgs, hq⟩ := hq
    refine conjoinT_all (fun g : CExpr => g.hasCon dynamicTy = false)
      (fun _ _ => hasCon_boolOpT_dyn _) (fun a ha => ?_) hq
    obtain ⟨p, hp, hpa⟩ := List.mapM_option_mem hgs a ha
    exact hasCon_lowerRangeF hsf hcs hcc hfd fuel hpa (hasCon_rangeAtoms hcc hp)

/-- The Core term of a constraint (`LocExpr.lowerRange`) that mentions no `$Dynamic` mentions
none, in a context whose constrained bases, constraints and types of state-reading functions
mention none. -/
theorem hasCon_lowerRange {Γ : UnorderedProgram}
    (hsf : SfTysKept boxTy dynamicTy Γ)
    (hcs : ∀ k ∈ Γ.constrained, ltyHasCon dynamicTy k.base = false)
    (hcc : ∀ k ∈ Γ.constrained, k.constraint.hasCon dynamicTy = false)
    (hfd : ∀ r d, Γ.findField? r = some d → (fieldDeclTy d).hasCon dynamicTy = false) :
    ∀ {e : Expr} {g : CExpr}, LocExpr.lowerRange Γ e = some g →
      e.hasCon dynamicTy = false → g.hasCon dynamicTy = false :=
  fun h he => hasCon_lowerRangeF hsf hcs hcc hfd _ h he

/-- The range of a quantifier binder (`quantRange`) mentions no `$Dynamic`, in a context whose
constraints and types of state-reading functions mention none. -/
theorem hasCon_quantRange_dyn {Γ : UnorderedProgram}
    (hsf : SfTysKept boxTy dynamicTy Γ)
    (hcs : ∀ k ∈ Γ.constrained, ltyHasCon dynamicTy k.base = false)
    (hcc : ∀ k ∈ Γ.constrained, k.constraint.hasCon dynamicTy = false)
    (hfd : ∀ r d, Γ.findField? r = some d → (fieldDeclTy d).hasCon dynamicTy = false)
    {ty : Option LMonoTy} {s : StateLabel} {g : CExpr} (h : quantRange Γ ty s = some g) :
    g.hasCon dynamicTy = false := by
  rw [quantRange_eq_rangeAt] at h
  unfold rangeAt at h
  refine hasCon_rangeWith_dyn (fun c q hq => ?_) (by simp [LExpr.hasCon]) h
  exact predRange_all (fun g : CExpr => g.hasCon dynamicTy = false)
    (fun _ _ => hasCon_boolOpT_dyn _)
    (fun _ hp _ hq => hasCon_lowerRange hsf hcs hcc hfd hq (hasCon_rangeAtoms hcc hp)) hq

mutual
/-- The erasure of an expression that mentions no `$Dynamic` mentions none, in a context whose
constrained bases, constraints, declared field types and types of state-reading functions mention
none. -/
theorem hasCon_lower {Γ : UnorderedProgram}
    (hsf : SfTysKept boxTy dynamicTy Γ)
    (hcs : ∀ k ∈ Γ.constrained, ltyHasCon dynamicTy k.base = false)
    (hcc : ∀ k ∈ Γ.constrained, k.constraint.hasCon dynamicTy = false)
    (hfd : ∀ r d, Γ.findField? r = some d → (fieldDeclTy d).hasCon dynamicTy = false) :
    ∀ e : Expr, Expr.hasCon dynamicTy e = false → ∀ (s : StateLabel := .current),
      (LocExpr.lower Γ e s).hasCon dynamicTy = false
  | .const .. => fun h _ => by simpa [LocExpr.lower, Expr.hasCon, LExpr.hasCon] using h
  | .bvar .. => fun _ _ => by simp [LocExpr.lower, LExpr.hasCon]
  | .op _ o ty => fun h _ => by
    simp only [LocExpr.lower]
    cases hf : Γ.findStateFunc? o.name with
    | some f => exact hasCon_callT hsf hcs (List.mem_of_find?_eq_some hf) _
    | none =>
      cases ty <;> simp_all [Expr.hasCon, LExpr.hasCon,
        hasCon_eraseMono (d := dynamicTy) (by decide) hcs]
  | .read m l ty => fun h s => by
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at h
    exact hasCon_lower_read hsf hcs hcc hfd m ty l h.1 h.2 s
  | .abs _ _ ty e => fun h s => by
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at h
    have := hasCon_lower hsf hcs hcc hfd e h.2 s
    cases ty <;> simp_all [LocExpr.lower, LExpr.hasCon,
      hasCon_eraseMono (d := dynamicTy) (by decide) hcs]
  | .quant m k _ ty tr e => fun h s => by
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at h
    have h1 := hasCon_lower hsf hcs hcc hfd tr h.1.2 s
    cases hq : quantRange Γ ty s with
    | none =>
      have h2 := hasCon_guardObj_dyn Γ ty k (h := .read Core.coreLoc (s.ident heapIdent) none)
        (o := .bvar m 0) rfl rfl (hasCon_lower hsf hcs hcc hfd e h.2 s)
      cases ty <;> simp_all [LocExpr.lower, LExpr.hasCon, guardRange,
        hasCon_eraseMono (d := dynamicTy) (by decide) hcs]
    | some g =>
      have hg := hasCon_quantRange_dyn hsf hcs hcc hfd hq
      have hb : (guardRange Γ ty k s (LocExpr.lower Γ e s)).hasCon dynamicTy = false := by
        have he := hasCon_lower hsf hcs hcc hfd e h.2 s
        simp only [guardRange, hq, Option.elim]
        cases k <;> simp only [guardQ, boolOpT, LMonoTy.arrow, LMonoTy.bool, LExpr.hasCon,
          Option.any_some, LMonoTy.hasCon, List.isEmpty_cons, Bool.false_and, LMonoTy.hasCon.list,
          List.isEmpty_nil, Bool.true_and, Bool.or_false, Bool.or_self, Bool.false_or, hg, he,
          beq_eq_false_iff_ne, ne_eq] <;> decide
      have h2 := hasCon_guardObj_dyn Γ ty k (h := .read Core.coreLoc (s.ident heapIdent) none)
        (o := .bvar m 0) rfl rfl hb
      cases ty <;> simp_all [LocExpr.lower, LExpr.hasCon,
        hasCon_eraseMono (d := dynamicTy) (by decide) hcs]
  | .app _ f x => fun h s => by
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at h
    simp only [LocExpr.lower, LExpr.hasCon, Bool.or_eq_false_iff]
    exact ⟨hasCon_lower hsf hcs hcc hfd f h.1 s, hasCon_lower hsf hcs hcc hfd x h.2 s⟩
  | .eq _ f x => fun h s => by
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at h
    simp only [LocExpr.lower, LExpr.hasCon, Bool.or_eq_false_iff]
    exact ⟨hasCon_lower hsf hcs hcc hfd f h.1 s, hasCon_lower hsf hcs hcc hfd x h.2 s⟩
  | .ite _ c t e => fun h s => by
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at h
    simp only [LocExpr.lower, LExpr.hasCon, Bool.or_eq_false_iff]
    exact ⟨⟨hasCon_lower hsf hcs hcc hfd c h.1.1 s, hasCon_lower hsf hcs hcc hfd t h.1.2 s⟩,
      hasCon_lower hsf hcs hcc hfd e h.2 s⟩
/-- `hasCon_lower` for the read of a location. -/
theorem hasCon_lower_read {Γ : UnorderedProgram}
    (hsf : SfTysKept boxTy dynamicTy Γ)
    (hcs : ∀ k ∈ Γ.constrained, ltyHasCon dynamicTy k.base = false)
    (hcc : ∀ k ∈ Γ.constrained, k.constraint.hasCon dynamicTy = false)
    (hfd : ∀ r d, Γ.findField? r = some d → (fieldDeclTy d).hasCon dynamicTy = false)
    (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    ∀ l : Location, ty.any (LMonoTy.hasCon dynamicTy) = false →
      Location.hasCon dynamicTy l = false → ∀ (s : StateLabel := .current),
      (Location.lower Γ m ty l s).hasCon dynamicTy = false
  | .var _ => fun h _ _ => by
    cases ty <;> simp_all [Location.lower, LExpr.hasCon,
      hasCon_eraseMono (d := dynamicTy) (by decide) hcs]
  | .field r f => fun _ h s => by
    simp only [Location.hasCon] at h
    have hr := hasCon_lower hsf hcs hcc hfd r h s
    simp only [Location.lower]
    split
    · rename_i d hd
      have ht : (fieldMonoTy Γ d).hasCon dynamicTy = false := by
        rw [fieldMonoTy_eq]; exact hasCon_eraseMono (by decide) hcs (hfd _ _ hd)
      simp only [dynamicTy] at ht hr
      simp [LExpr.hasCon, readT, apiCall, LExpr.mkApp, fieldConst, fieldTy, heapTy, compositeTy,
        LMonoTy.hasCon, LMonoTy.hasCon.list, LMonoTy.arrow, dynamicTy, ht, hr]
    · simp [unsupportedRead, unsupportedTerm, LExpr.hasCon, hr]
  | .elem a i => fun ht h s => by
    simp only [Location.hasCon, Bool.or_eq_false_iff] at h
    have ha := hasCon_lower hsf hcs hcc hfd a h.1 s
    have hi := hasCon_lower hsf hcs hcc hfd i h.2 s
    cases ty with
    | none => simp [Location.lower, unsupportedRead, unsupportedTerm, LExpr.hasCon, ha, hi]
    | some t =>
      simp only [Option.any_some] at ht
      have hte := hasCon_eraseMono (d := dynamicTy) (by decide) hcs ht
      simp only [dynamicTy] at hte ha hi
      simp [Location.lower, LExpr.hasCon, elemAtT, selectT, readT, apiCall, LExpr.mkApp,
        elemsField, elemMapTy, fieldTy, heapTy, compositeTy, LMonoTy.hasCon, LMonoTy.hasCon.list,
        LMonoTy.arrow, LMonoTy.int, dynamicTy, hte, ha, hi]
  | .stateAt e t => fun _ h _ => by
    simp only [Location.hasCon] at h
    simpa [Location.lower] using hasCon_lower hsf hcs hcc hfd e h t
end

/-- The expression `e'` of the output reads back as the expression `e` of the input with its
metadata reset, and mentions no `$Dynamic`. -/
@[expose] def ExprRel (e e' : Expr) : Prop :=
  sigExpr boxTy dynamicTy boxOp e' = sigExpr boxTy boxTy id e ∧ Expr.hasCon dynamicTy e' = false

/-- The Core term `e'` of the output reads back as the Core term `e` of the input with its
metadata reset, and mentions no `$Dynamic`. -/
@[expose] def CExprRel (e e' : CExpr) : Prop :=
  sigCExpr boxTy dynamicTy boxOp e' = sigCExpr boxTy boxTy id e ∧ e'.hasCon dynamicTy = false

namespace CtxRen

variable {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ')
include hc

/-- No declared type of a field of the output mentions `$Dynamic`. -/
theorem fieldDeclDyn {r : FieldRef} {d : FieldDecl} (h : Γ'.findField? r = some d) :
    (fieldDeclTy d).hasCon dynamicTy = false := by
  obtain ⟨c', hc', -, hd', -⟩ := mem_of_findField h
  have := hc.fieldsDyn c' hc' d hd'
  rcases d with ⟨n, ⟨vs, t⟩⟩
  exact this

/-- The renaming keeps the operators of the erasures of the output's reads. -/
theorem readOps : ReadOpsKept boxTy dynamicTy boxOp Γ' := by
  refine ⟨boxOp_eq_self (by decide) (by decide) (by decide),
    boxOp_eq_self (by decide) (by decide) (by decide), fun r d h => ?_,
    boxOp_eq_self (by decide) (by decide) (by decide), boxOp_elemsName,
    boxOp_eq_self (by decide) (by decide) (by decide),
    boxOp_eq_self (by decide) (by decide) (by decide),
    boxOp_eq_self (by decide) (by decide) (by decide),
    boxOp_eq_self (by decide) (by decide) (by decide),
    boxOp_eq_self (by decide) (by decide) (by decide), fun t ht => ?_, fun c hc' => ?_⟩
  · obtain ⟨-, -, -, -, h⟩ := hc.findField' h
    exact h
  · rw [boxOp_arrayTagName, boxSwapTy_eq_renCon t (ht.resolve_right (by decide))]; rfl
  · obtain ⟨c₀, hc₀, hn⟩ :=
      List.mem_map.1 (hc.compNames ▸ List.mem_map_of_mem (f := CompositeDecl.name) hc')
    exact hn ▸ (hc.boxNames c₀ hc₀).1

/-- An erased expression of the output mentions no `$Dynamic`. -/
theorem hasCon_eraseExpr {e' : Expr} (he : Expr.hasCon dynamicTy e' = false) :
    (eraseExpr Γ' e').hasCon dynamicTy = false :=
  hasCon_lower hc.stateFns.2 hc.constrainedDyn hc.constraintsDyn
    (fun _ _ h => hc.fieldDeclDyn h) e' he

/-- The erasure of an expression of the output, renamed back, is the erasure of the input's,
up to metadata. -/
theorem eraseExpr {e e' : Expr} (he : ExprRel e e') :
    sigCExpr boxTy dynamicTy boxOp (Sem.eraseExpr Γ' e') =
      sigCExpr boxTy boxTy id (Sem.eraseExpr Γ e) := by
  rw [eraseExpr_sig boxOp hc.names hc.stateFns.1 hc.stateFns.2 hc.mangle hc.sigStable hc.readOps
    (fun _ _ h => hc.fieldDeclDyn h) (by decide)
      (renCon_eq_stampTy_iff (by decide) (by decide)) nullOpsKept_boxOp hc.constraintsDyn _ he.2,
      hc.readBack, he.1,
    ← eraseExpr_self id hc.namesId (sfOpsKept_id Γ) (readOpsKept_id boxTy Γ) nullOpsKept_id]

/-- **Related expressions evaluate to related values**, or both have no value, in related
factories and stores. -/
theorem ceval {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f') {σ σ' : Store}
    (hσ : StoreRen boxTy dynamicTy f σ σ') {e e' : Expr} (he : ExprRel e e') :
    Option.Rel (ValRen boxTy dynamicTy f.model.tcInterp) (Sem.ceval Γ f σ e)
      (Sem.ceval Γ' f' σ' e') := by
  have h := eval_ren box_reserved hf hσ (hc.hasCon_eraseExpr he.2)
  rw [← eval_sigExpr (on := boxOp), hc.eraseExpr he, eval_sigExpr, LExpr.renSig_self] at h
  exact h

end CtxRen

/-- **Related Core terms evaluate to related values**, or both have no value. -/
theorem CExprRel.eval {e e' : CExpr} (he : CExprRel e e') {f f' : Fac}
    (hf : FacRen boxTy dynamicTy boxOp f f') {σ σ' : Store}
    (hσ : StoreRen boxTy dynamicTy f σ σ') :
    Option.Rel (ValRen boxTy dynamicTy f.model.tcInterp) (Core.Expression.eval f σ e)
      (Core.Expression.eval f' σ' e') := by
  have h := eval_ren box_reserved hf hσ he.2
  rw [← eval_sigExpr (on := boxOp), he.1, eval_sigExpr, LExpr.renSig_self] at h
  exact h

/-- The erasures of related expressions are related. -/
theorem CtxRen.eraseRel {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ') {e e' : Expr}
    (he : ExprRel e e') : CExprRel (Sem.eraseExpr Γ e) (Sem.eraseExpr Γ' e') :=
  ⟨hc.eraseExpr he, hc.hasCon_eraseExpr he.2⟩

/-! ## Base commands -/

/-- The output's event `e'` is the input's `e` under related factories: the same kind, label and
metadata, and a condition of a related value. -/
@[expose] def DynEv : Event Core.Expression → Event Core.Expression → Prop
  | .assert e, .assert e' | .check e, .check e' | .assume e, .assume e' | .cover e, .cover e' =>
    FacRen boxTy dynamicTy boxOp e.factory e'.factory ∧ e'.label = e.label ∧
      e'.metadata = e.metadata ∧
      Option.Rel (ValRen boxTy dynamicTy e.factory.model.tcInterp)
        (Core.Expression.eval e.factory e.store e.expr)
        (Core.Expression.eval e'.factory e'.store e'.expr)
  | _, _ => False

/-- A type scheme renamed back to itself is itself. -/
theorem sigLTy_box (t : LTy) : sigLTy boxTy boxTy t = t := by
  rcases t with ⟨vs, m⟩
  simp [sigLTy, sigTy, mapLTyTys, LMonoTy.renCon_self]

/-- A value is of a type scheme exactly when a related value is of the scheme renamed back. -/
theorem valueOfTy_ren {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f') {v v' : SemValue}
    (hv : ValRen boxTy dynamicTy f.model.tcInterp v v') {t : LTy}
    (ht : ltyHasCon dynamicTy t = false) :
    HasVal.valueOfTy (P := Core.Expression) f v (sigLTy boxTy dynamicTy t) ↔
      HasVal.valueOfTy (P := Core.Expression) f' v' t := by
  rcases t with ⟨_ | ⟨x, xs⟩, m⟩
  · exact isOfTy_ren hf hv ht
  · simp [HasVal.valueOfTy, sigLTy, mapLTyTys, LTy.toMonoType?]

/-- A Core base command of the output that mentions no `$Dynamic`. -/
@[expose] def CCmdDynFree : Cmd Core.Expression → Prop
  | .init _ t (.det e) _ => ltyHasCon dynamicTy t = false ∧ e.hasCon dynamicTy = false
  | .init _ t .nondet _ => ltyHasCon dynamicTy t = false
  | .set _ (.det e) _ | .assert _ e _ | .check _ e _ | .assume _ e _ | .cover _ e _ =>
    e.hasCon dynamicTy = false
  | .set _ .nondet _ => True

/-- The Core base command `k'` of the output reads back as the Core base command `k` of the
input with its metadata reset, and mentions no `$Dynamic`. -/
@[expose] def CBaseRel (k k' : Cmd Core.Expression) : Prop :=
  sigCCmd boxTy dynamicTy boxOp k' = sigCCmd boxTy boxTy id k ∧ CCmdDynFree k'

/-- A base command of the output that mentions no `$Dynamic`, in the expressions of the location
it writes too. -/
@[expose] def CmdDynFree : Cmd CortexExpression → Prop
  | .init _ t (.det e) _ => ltyHasCon dynamicTy t = false ∧ Expr.hasCon dynamicTy e = false
  | .init _ t .nondet _ => ltyHasCon dynamicTy t = false
  | .set l (.det e) _ =>
    (∀ x ∈ l.exprs, Expr.hasCon dynamicTy x = false) ∧ Expr.hasCon dynamicTy e = false
  | .set l .nondet _ => ∀ x ∈ l.exprs, Expr.hasCon dynamicTy x = false
  | .assert _ e _ | .check _ e _ | .assume _ e _ | .cover _ e _ => Expr.hasCon dynamicTy e = false

/-- The base command `k'` of the output reads back as the base command `k` of the input with
its metadata reset, and mentions no `$Dynamic`. -/
@[expose] def BaseRel (k k' : Cmd CortexExpression) : Prop :=
  sigCmd boxTy dynamicTy boxOp k' = sigCmd boxTy boxTy id k ∧ CmdDynFree k'

mutual
/-- A signature map keeps whether an expression has a time binder. -/
theorem timePure_renSig {a b : String} {on : String → String} :
    ∀ e : Expr, (Expr.renSig a b on e).timePure = e.timePure
  | .const .. | .op .. | .bvar .. => rfl
  | .read _ l _ => by simp only [Expr.renSig, LocExpr.timePure, timePure_renSig_loc l]
  | .abs _ _ _ e => by simp only [Expr.renSig, LocExpr.timePure, timePure_renSig e]
  | .quant _ _ _ _ tr e => by
    simp only [Expr.renSig, LocExpr.timePure, timePure_renSig tr, timePure_renSig e]
  | .app _ f x => by simp only [Expr.renSig, LocExpr.timePure, timePure_renSig f, timePure_renSig x]
  | .ite _ c t e => by
    simp only [Expr.renSig, LocExpr.timePure, timePure_renSig c, timePure_renSig t,
      timePure_renSig e]
  | .eq _ x y => by simp only [Expr.renSig, LocExpr.timePure, timePure_renSig x, timePure_renSig y]
/-- A signature map keeps whether a location is or has a time binder. -/
theorem timePure_renSig_loc {a b : String} {on : String → String} :
    ∀ l : Location, (Location.renSig a b on l).timePure = l.timePure
  | .var _ | .stateAt .. => rfl
  | .field r _ => by simp only [Location.renSig, Location.timePure, timePure_renSig r]
  | .elem x i => by
    simp only [Location.renSig, Location.timePure, timePure_renSig x, timePure_renSig i]
end

mutual
/-- Resetting the metadata keeps whether an expression has a time binder. -/
theorem timePure_coreMd : ∀ e : Expr, (Expr.coreMd e).timePure = e.timePure
  | .const .. | .op .. | .bvar .. => rfl
  | .read _ l _ => by simp only [Expr.coreMd, LocExpr.timePure, timePure_coreMd_loc l]
  | .abs _ _ _ e => by simp only [Expr.coreMd, LocExpr.timePure, timePure_coreMd e]
  | .quant _ _ _ _ tr e => by
    simp only [Expr.coreMd, LocExpr.timePure, timePure_coreMd tr, timePure_coreMd e]
  | .app _ f x => by simp only [Expr.coreMd, LocExpr.timePure, timePure_coreMd f, timePure_coreMd x]
  | .ite _ c t e => by
    simp only [Expr.coreMd, LocExpr.timePure, timePure_coreMd c, timePure_coreMd t,
      timePure_coreMd e]
  | .eq _ x y => by simp only [Expr.coreMd, LocExpr.timePure, timePure_coreMd x, timePure_coreMd y]
/-- Resetting the metadata keeps whether a location is or has a time binder. -/
theorem timePure_coreMd_loc : ∀ l : Location, (Location.coreMd l).timePure = l.timePure
  | .var _ | .stateAt .. => rfl
  | .field r _ => by simp only [Location.coreMd, Location.timePure, timePure_coreMd r]
  | .elem x i => by
    simp only [Location.coreMd, Location.timePure, timePure_coreMd x, timePure_coreMd i]
end

/-- The signature map on expressions keeps whether an expression has a time binder. -/
theorem timePure_sigExpr {a b : String} {on : String → String} (e : Expr) :
    (sigExpr a b on e).timePure = e.timePure := by
  rw [sigExpr, timePure_coreMd, timePure_renSig]

/-- Related expressions have the same time binders. -/
theorem ExprRel.timePure {e e' : Expr} (h : ExprRel e e') : e'.timePure = e.timePure := by
  have hP := congrArg LocExpr.timePure h.1
  rwa [timePure_sigExpr, timePure_sigExpr] at hP

/-- The expressions of a base command after a map are the images of its expressions. -/
theorem exprs_mapBaseCmd (g : Expr → Expr) (t : LTy → LTy) (k : Cmd CortexExpression) :
    (IRCmd.cmd (mapBaseCmd g t k)).exprs = (IRCmd.cmd k).exprs.map g := by
  rcases k with ⟨x, ty, e | _, md⟩ | ⟨l, e | _, md⟩ | _ | _ | _ <;> (try cases l) <;>
    simp [mapBaseCmd, IRCmd.exprs, mapExprOrNondet, mapLocExprs, Location.exprs]

/-- Related base commands have the same time binders in their expressions. -/
theorem BaseRel.timePure {k k' : Cmd CortexExpression} (h : BaseRel k k') :
    (IRCmd.cmd k').exprs.all (·.timePure) = (IRCmd.cmd k).exprs.all (·.timePure) := by
  have hP := congrArg (fun k => (IRCmd.cmd k).exprs.all (·.timePure)) h.1
  simpa only [sigCmd, exprs_mapBaseCmd, List.all_map, Function.comp_def, timePure_sigExpr]
    using hP

variable {f f' : Fac} {σ σ' : Store}

/-- **A base command of the input is simulated by a related one of the output**, from related
stores to related stores, with related events. -/
theorem baseCmd_sim (hf : FacRen boxTy dynamicTy boxOp f f')
    (hσ : StoreRen boxTy dynamicTy f σ σ') {k k' : Cmd Core.Expression} (hk : CBaseRel k k')
    {σ₁ : Store} {evs : Trace Core.Expression} (h : EvalCmdE Core.Expression f σ k σ₁ evs) :
    ∃ σ₁' evs', EvalCmdE Core.Expression f' σ' k' σ₁' evs' ∧
      StoreRen boxTy dynamicTy f σ₁ σ₁' ∧ List.Rel₂ DynEv evs evs' := by
  obtain ⟨hk, hd⟩ := hk
  have hvar := Core.coreEvaluator_WellFormedSemanticEvalVar f'
  cases h with
  | eval_init he hi ht _ =>
    rcases k' with ⟨x', t', e' | _, md'⟩ | _ | _ | _ | _ <;>
      simp only [sigCCmd, ExprOrNondet.map, Cmd.init.injEq, reduceCtorEq,
        ExprOrNondet.det.injEq, sigLTy_box, false_and, and_false] at hk
    obtain ⟨rfl, rfl, he', rfl⟩ := hk
    obtain ⟨hdt, hde⟩ := hd
    rcases option_rel_cases ((show CExprRel _ e' from ⟨he', hde⟩).eval hf hσ) with
      ⟨h1, -⟩ | ⟨v₁, v', h1, h2, hv⟩
    · rw [he] at h1; cases h1
    rw [he] at h1
    cases h1
    obtain ⟨σ₁', hi', hσ₁⟩ := initState_ren hσ hv hi
    exact ⟨σ₁', [], .eval_init h2 hi' ((valueOfTy_ren hf hv hdt).1 ht) hvar, hσ₁, .nil⟩
  | eval_init_unconstrained hi ht _ =>
    rcases k' with ⟨x', t', _ | _, md'⟩ | _ | _ | _ | _ <;>
      simp only [sigCCmd, ExprOrNondet.map, Cmd.init.injEq, reduceCtorEq,
        sigLTy_box, false_and, and_false] at hk
    obtain ⟨rfl, rfl, -, rfl⟩ := hk
    rcases t' with ⟨_ | ⟨y, ys⟩, m⟩
    · obtain ⟨v', hv, -⟩ := isOfTy_exists_right hf (t := m) hd ht
      obtain ⟨σ₁', hi', hσ₁⟩ := initState_ren hσ hv hi
      exact ⟨σ₁', [], .eval_init_unconstrained hi' ((valueOfTy_ren hf hv hd).1 ht) hvar, hσ₁,
        .nil⟩
    · simp [HasVal.valueOfTy, sigLTy, mapLTyTys, LTy.toMonoType?] at ht
  | eval_set he hu hst _ =>
    rcases k' with _ | ⟨x', e' | _, md'⟩ | _ | _ | _ <;>
      simp only [sigCCmd, ExprOrNondet.map, Cmd.set.injEq, reduceCtorEq,
        ExprOrNondet.det.injEq, false_and, and_false] at hk
    obtain ⟨rfl, he', rfl⟩ := hk
    rcases option_rel_cases ((show CExprRel _ e' from ⟨he', hd⟩).eval hf hσ) with
      ⟨h1, -⟩ | ⟨v₁, v', h1, h2, hv⟩
    · rw [he] at h1; cases h1
    rw [he] at h1
    cases h1
    obtain ⟨σ₁', hu', hσ₁⟩ := updateState_ren hσ hv hu
    exact ⟨σ₁', [], .eval_set h2 hu' ((valueOfStoredTy_ren hf hσ hv).1 hst) hvar, hσ₁, .nil⟩
  | eval_set_nondet hu hst _ =>
    rcases k' with _ | ⟨x', _ | _, md'⟩ | _ | _ | _ <;>
      simp only [sigCCmd, ExprOrNondet.map, Cmd.set.injEq, reduceCtorEq,
        false_and, and_false] at hk
    obtain ⟨rfl, -, rfl⟩ := hk
    obtain ⟨w, hw, -, hvt, hws⟩ := valueOfStoredTy_iff.1 hst
    rcases option_rel_cases (hσ x') with ⟨h1, -⟩ | ⟨w₁, w', h1, -, hw'⟩
    · rw [hw] at h1; cases h1
    rw [hw] at h1
    cases h1
    obtain ⟨v', hv, -⟩ := valRen_exists_right box_reserved.1 hvt hw'.hasCon
      (hw'.sort.symm.trans hws)
    obtain ⟨σ₁', hu', hσ₁⟩ := updateState_ren hσ hv hu
    exact ⟨σ₁', [], .eval_set_nondet hu' ((valueOfStoredTy_ren hf hσ hv).1 hst) hvar, hσ₁, .nil⟩
  | eval_assert =>
    rcases k' with _ | _ | ⟨_ | _ | _, l', e', md'⟩ <;>
      simp only [sigCCmd, Cmd.event.injEq, reduceCtorEq, true_and, false_and] at hk
    obtain ⟨rfl, he', rfl⟩ := hk
    have hev := (show CExprRel _ e' from ⟨he', hd⟩).eval hf hσ
    exact ⟨σ', _, .eval_assert, hσ, .cons ⟨hf, rfl, rfl, hev⟩ (.cons ⟨hf, rfl, rfl, hev⟩ .nil)⟩
  | eval_check =>
    rcases k' with _ | _ | ⟨_ | _ | _ | _, l', e', md'⟩ <;>
      simp only [sigCCmd, Cmd.event.injEq, reduceCtorEq, true_and, false_and] at hk
    obtain ⟨rfl, he', rfl⟩ := hk
    exact ⟨σ', _, .eval_check, hσ, .cons ⟨hf, rfl, rfl, (show CExprRel _ e' from ⟨he', hd⟩).eval
      hf hσ⟩ .nil⟩
  | eval_assume =>
    rcases k' with _ | _ | ⟨_ | _ | _, l', e', md'⟩ <;>
      simp only [sigCCmd, Cmd.event.injEq, reduceCtorEq, true_and, false_and] at hk
    obtain ⟨rfl, he', rfl⟩ := hk
    exact ⟨σ', _, .eval_assume, hσ, .cons ⟨hf, rfl, rfl, (show CExprRel _ e' from ⟨he', hd⟩).eval
      hf hσ⟩ .nil⟩
  | eval_cover =>
    rcases k' with _ | _ | ⟨_ | _ | _, l', e', md'⟩ <;>
      simp only [sigCCmd, Cmd.event.injEq, reduceCtorEq, true_and, false_and] at hk
    obtain ⟨rfl, he', rfl⟩ := hk
    exact ⟨σ', _, .eval_cover, hσ, .cons ⟨hf, rfl, rfl, (show CExprRel _ e' from ⟨he', hd⟩).eval
      hf hσ⟩ .nil⟩

/-- A value is written safely in a heap exactly when a related value is in a related heap. -/
theorem writeSafe_ren (hf : FacRen boxTy dynamicTy boxOp f f') {h h' v v' : SemValue}
    (hh : ValRen boxTy dynamicTy f.model.tcInterp h h')
    (hv : ValRen boxTy dynamicTy f.model.tcInterp v v') :
    WriteSafe f h v ↔ WriteSafe f' h' v' :=
  safeRef_ren hf hh hv

/-- Writes of related values that keep stores related are safe when the input's writes are. -/
theorem safeWrites_ren (hf : FacRen boxTy dynamicTy boxOp f f')
    (hσ : StoreRen boxTy dynamicTy f σ σ') {σ₁ σ₁' : Store}
    (hσ₁ : StoreRen boxTy dynamicTy f σ₁ σ₁') {h h' : SemValue}
    (hh : ValRen boxTy dynamicTy f.model.tcInterp h h')
    (hs : ∀ x v, σ₁ x = some v → σ x ≠ some v → WriteSafe f h v) :
    ∀ x v', σ₁' x = some v' → σ' x ≠ some v' → WriteSafe f' h' v' := by
  intro x v' h1 h2
  rcases option_rel_cases (hσ₁ x) with ⟨-, h3⟩ | ⟨v, v₁, h3, h4, hv⟩
  · rw [h1] at h3; cases h3
  rw [h1] at h4
  cases h4
  refine (writeSafe_ren hf hh hv).1 (hs x v h3 fun h5 => h2 ?_)
  rcases option_rel_cases (hσ x) with ⟨h6, -⟩ | ⟨w, w', h6, h7, hw⟩
  · rw [h5] at h6; cases h6
  rw [h5] at h6
  cases h6
  rw [h7, (valRen_inj hw hv).1 rfl]

/-! ## Time stamps -/

/-- The stamped values `E'` are `E` under the renaming: related stores and heaps. -/
structure EntryRen (F : Fac) (E E' : EntryVals) : Prop where
  /-- The stores are related. -/
  store : StoreRen boxTy dynamicTy F E.store E'.store
  /-- The heaps are related. -/
  heap : ValRen boxTy dynamicTy F.model.tcInterp E.heap E'.heap

/-- The time stamps `T'` are `T` under the renaming: related entry values and related snapshots
at each label, or no snapshot in both. -/
structure StampsRen (F : Fac) (T T' : Stamps) : Prop where
  /-- The entry values are related. -/
  entry : EntryRen F T.entry T'.entry
  /-- The snapshots are related. -/
  snapshots : ∀ l, Option.Rel (EntryRen F) (T.snapshots l) (T'.snapshots l)

/-- Reading a name in related stamped values, falling back to related stores, gives related
values. -/
theorem EntryRen.read {F : Fac} {E E' : EntryVals} (hE : EntryRen F E E')
    (hσ : StoreRen boxTy dynamicTy F σ σ') (x : Core.CoreIdent) :
    Option.Rel (ValRen boxTy dynamicTy F.model.tcInterp) (E.read σ x) (E'.read σ' x) := by
  unfold EntryVals.read
  rcases option_rel_cases (hE.store x) with ⟨h1, h2⟩ | ⟨v, v', h1, h2, hv⟩ <;> rw [h1, h2] <;>
    split
  · exact .some hE.heap
  · exact hσ x
  · exact .some hv
  · exact .some hv

/-- Binding the stamp names of related stores by related stamps gives related stores. -/
theorem StampsRen.bind {F : Fac} {T T' : Stamps} (hT : StampsRen F T T')
    (hσ : StoreRen boxTy dynamicTy F σ σ') :
    StoreRen boxTy dynamicTy F (T.bind σ) (T'.bind σ') := by
  intro y
  unfold Stamps.bind
  split
  · next l x _ =>
    rcases option_rel_cases (hT.snapshots l) with ⟨h1, h2⟩ | ⟨E, E', h1, h2, hE⟩ <;>
      rw [h1, h2]
    · exact hσ _
    · exact hE.read hσ _
  · split
    · exact hT.entry.read hσ _
    · exact hσ y

/-- The stamps of entering related stores and heaps are related. -/
theorem StampsRen.init {F : Fac} (hσ : StoreRen boxTy dynamicTy F σ σ') {h h' : SemValue}
    (hh : ValRen boxTy dynamicTy F.model.tcInterp h h') :
    StampsRen F (.init σ h) (.init σ' h') :=
  ⟨⟨hσ, hh⟩, fun _ => .none⟩

/-- Recording related stores and heaps at a label in related stamps gives related stamps. -/
theorem StampsRen.record {F : Fac} {T T' : Stamps} (hT : StampsRen F T T') (l : String)
    (hσ : StoreRen boxTy dynamicTy F σ σ') {h h' : SemValue}
    (hh : ValRen boxTy dynamicTy F.model.tcInterp h h') :
    StampsRen F (T.record l σ h) (T'.record l σ' h') := by
  refine ⟨hT.entry, fun l' => ?_⟩
  simp only [Stamps.record]
  split
  · exact .some ⟨hσ, hh⟩
  · exact hT.snapshots l'

/-! ## States and events -/

/-- The output's state `s'` is the input's `s` under related factories: related stores, heaps,
exceptions and time stamps. -/
structure StRel (s s' : CState) : Prop where
  /-- The factories are related. -/
  fac : FacRen boxTy dynamicTy boxOp s.env.factory s'.env.factory
  /-- The stores are related. -/
  store : StoreRen boxTy dynamicTy s.env.factory s.env.store s'.env.store
  /-- The heaps are related. -/
  heap : ValRen boxTy dynamicTy s.env.factory.model.tcInterp s.heap s'.heap
  /-- The tags of the arrays of distinct element types are distinct under the input's factory
  (`RefTagModel.arrayTagsDistinct`), so that an array of the input has one element type. -/
  tags : ∀ t t', t ≠ t' →
    apiFails s.env.factory [] (.eq Core.coreLoc (arrayTagT t) (arrayTagT t'))
  /-- Both states record no exception, or both record related exceptions. -/
  exn : Option.Rel (ValRen boxTy dynamicTy s.env.factory.model.tcInterp) s.exn s'.exn
  /-- The time stamps are related. -/
  times : StampsRen s.env.factory s.times s'.times

/-- The store a check reads in related states, from related stores, is related. -/
theorem StRel.checkStore {s s' : CState} (hs : StRel s s')
    (hσ : StoreRen boxTy dynamicTy s.env.factory σ σ') :
    StoreRen boxTy dynamicTy s.env.factory (s.checkStore σ) (s'.checkStore σ') :=
  hs.times.bind hσ

/-- The output's events are the input's under related factories, one by one. -/
@[expose] def EvRel (evs evs' : Trace Core.Expression) : Prop := List.Rel₂ DynEv evs evs'

/-- Related event lists append to related event lists. -/
theorem EvRel.append {a a' b b' : Trace Core.Expression} (h : EvRel a a') (h' : EvRel b b') :
    EvRel (a ++ b) (a' ++ b') := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h ih

/-- The output's command `c'` reads back as the input's `c` with its metadata reset, and mentions
no `$Dynamic`. -/
@[expose] def CmdRel (c c' : IRCmd) : Prop :=
  sigIRCmd boxTy dynamicTy boxOp c' = sigIRCmd boxTy boxTy id c ∧
    (∀ e ∈ LowerGlobals.cmdExprs c', Expr.hasCon dynamicTy e = false) ∧
    ∀ t ∈ cmdTys c', ltyHasCon dynamicTy t = false

/-- A command related to a base command is a related base command. -/
theorem cmdRel_cmd {k : Cmd CortexExpression} {c' : IRCmd} (h : CmdRel (.cmd k) c') :
    ∃ k', c' = .cmd k' ∧ BaseRel k k' := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases c' with k' | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [sigIRCmd, mapCmd, reduceCtorEq, IRCmd.cmd.injEq] at h1
  refine ⟨k', rfl, h1, ?_⟩
  rcases k' with ⟨x, t, e | _, md⟩ | ⟨x, e | _, md⟩ | ⟨(_ | _ | _ | _), l, e, md⟩ <;>
    simp_all [CmdDynFree, LowerGlobals.cmdExprs, LowerGlobals.eOrN, cmdTys]

/-- A signature map keeps the variables of a Core term. -/
theorem getFvars_sigCExpr (a b : String) (on : String → String) (e : CExpr) :
    HasFvars.getFvars (P := Core.Expression) (sigCExpr a b on e) =
      HasFvars.getFvars (P := Core.Expression) e := by
  show LExpr.LExpr.getVars _ = LExpr.LExpr.getVars _
  rw [sigCExpr, LExpr.Proofs.getVars_replaceMetadata, getVars_eq_freeVars_idents,
    getVars_eq_freeVars_idents, LExpr.freeVars_renSig, List.map_map]
  rfl

/-- Related Core base commands both read `$heap` or both do not. -/
theorem readsHeap_rel {k k' : Cmd Core.Expression} (h : CBaseRel k k') :
    k'.readsHeap = k.readsHeap := by
  obtain ⟨h1, -⟩ := h
  have hf : ∀ e e' : CExpr, sigCExpr boxTy dynamicTy boxOp e' = sigCExpr boxTy boxTy id e →
      HasFvars.getFvars (P := Core.Expression) e' = HasFvars.getFvars (P := Core.Expression) e :=
    fun e e' he => by
      rw [← getFvars_sigCExpr boxTy dynamicTy boxOp e', he, getFvars_sigCExpr]
  rcases k' with _ | _ | ⟨(_ | _ | _ | _), l', e', md'⟩ <;>
    rcases k with _ | _ | ⟨(_ | _ | _ | _), l, e, md⟩ <;>
    simp only [sigCCmd, reduceCtorEq, Cmd.event.injEq, true_and, false_and] at h1 <;>
    first | (simp only [Cmd.readsHeap]; done) | simp only [Cmd.readsHeap, hf _ _ h1.2.1]

mutual
/-- Renaming keeps the variables the erasure of an expression at a stamp reads. -/
theorem hfvs_renSig (a b : String) (on : String → String) :
    ∀ (e : Expr) (s : StateLabel := .current),
      LocExpr.hfvs (Expr.renSig a b on e) s = LocExpr.hfvs e s
  | .const .., _ | .op .., _ | .bvar .., _ => by simp [Expr.renSig, LocExpr.hfvs]
  | .read _ l _, s => by simp only [Expr.renSig, LocExpr.hfvs]; exact hfvs_renSig_loc a b on l s
  | .abs _ _ _ e, s => by simp only [Expr.renSig, LocExpr.hfvs]; exact hfvs_renSig a b on e s
  | .quant _ _ _ _ x y, s | .app _ x y, s | .eq _ x y, s => by
    simp only [Expr.renSig, LocExpr.hfvs, hfvs_renSig a b on x s, hfvs_renSig a b on y s,
        Cortex.noReads_apply, List.map_nil, List.append_nil]
  | .ite _ c x y, s => by
    simp only [Expr.renSig, LocExpr.hfvs, hfvs_renSig a b on c s, hfvs_renSig a b on x s,
      hfvs_renSig a b on y s]
/-- `hfvs_renSig` for a location. -/
theorem hfvs_renSig_loc (a b : String) (on : String → String) :
    ∀ (l : Location) (s : StateLabel := .current),
      Location.hfvs (Location.renSig a b on l) s = Location.hfvs l s
  | .var _, _ => by simp [Location.renSig, Location.hfvs]
  | .field r _, s => by simp only [Location.renSig, Location.hfvs, hfvs_renSig a b on r s]
  | .elem x i, s => by
    simp only [Location.renSig, Location.hfvs, hfvs_renSig a b on x s, hfvs_renSig a b on i s]
  | .stateAt e t, _ => by simp only [Location.renSig, Location.hfvs, hfvs_renSig a b on e t]
end

mutual
/-- Setting the metadata keeps the variables the erasure of an expression at a stamp reads. -/
theorem hfvs_coreMd : ∀ (e : Expr) (s : StateLabel := .current),
    LocExpr.hfvs (Expr.coreMd e) s = LocExpr.hfvs e s
  | .const .., _ | .op .., _ | .bvar .., _ => by simp [Expr.coreMd, LocExpr.hfvs]
  | .read _ l _, s => by simp only [Expr.coreMd, LocExpr.hfvs]; exact hfvs_coreMd_loc l s
  | .abs _ _ _ e, s => by simp only [Expr.coreMd, LocExpr.hfvs]; exact hfvs_coreMd e s
  | .quant _ _ _ _ x y, s | .app _ x y, s | .eq _ x y, s => by
    simp only [Expr.coreMd, LocExpr.hfvs, hfvs_coreMd x s, hfvs_coreMd y s, Cortex.noReads_apply,
        List.map_nil, List.append_nil]
  | .ite _ c x y, s => by
    simp only [Expr.coreMd, LocExpr.hfvs, hfvs_coreMd c s, hfvs_coreMd x s, hfvs_coreMd y s]
/-- `hfvs_coreMd` for a location. -/
theorem hfvs_coreMd_loc : ∀ (l : Location) (s : StateLabel := .current),
    Location.hfvs (Location.coreMd l) s = Location.hfvs l s
  | .var _, _ => by simp [Location.coreMd, Location.hfvs]
  | .field r _, s => by simp only [Location.coreMd, Location.hfvs, hfvs_coreMd r s]
  | .elem x i, s => by
    simp only [Location.coreMd, Location.hfvs, hfvs_coreMd x s, hfvs_coreMd i s]
  | .stateAt e t, _ => by simp only [Location.coreMd, Location.hfvs, hfvs_coreMd e t]
end

/-- The read key of a key of an expression after a signature map: the operator `o` read as
`on o`, the binder type with the sort `a` read as `b`. -/
@[expose] def keyRen (a b : String) (on : String → String) : ReadKey → ReadKey
  | .op n => .op (on n)
  | .binder ty => .binder (ty.map (LMonoTy.renCon a b))

/-- A signature map of `b` to itself with the identity keeps the read keys. -/
theorem keyRen_self (b : String) : keyRen b b id = id := by
  funext n
  cases n with
  | op n => rfl
  | binder ty => cases ty <;> simp [keyRen, LMonoTy.renCon_self]

mutual
/-- A signature map keeps whether an expression at a stamp reads a location that is not a
variable, with the read set `rd` of the renamed read keys. -/
theorem hasRead_renSig (a b : String) (on : String → String) (rd : ReadsOf) :
    ∀ (e : Expr) (s : StateLabel),
      LocExpr.hasRead (Expr.renSig a b on e) s rd =
        LocExpr.hasRead e s (fun n => rd (keyRen a b on n))
  | .const .., _ | .op .., _ | .bvar .., _ => by simp [Expr.renSig, LocExpr.hasRead, keyRen]
  | .read _ l _, s => by
    simp only [Expr.renSig, LocExpr.hasRead]; exact hasRead_renSig_loc a b on rd l s
  | .abs _ _ _ e, s => by
    simp only [Expr.renSig, LocExpr.hasRead]; exact hasRead_renSig a b on rd e s
  | .quant _ _ _ _ x y, s => by
    simp only [Expr.renSig, LocExpr.hasRead, keyRen, hasRead_renSig a b on rd x s,
      hasRead_renSig a b on rd y s]
  | .app _ x y, s | .eq _ x y, s => by
    simp only [Expr.renSig, LocExpr.hasRead, hasRead_renSig a b on rd x s,
      hasRead_renSig a b on rd y s]
  | .ite _ c x y, s => by
    simp only [Expr.renSig, LocExpr.hasRead, hasRead_renSig a b on rd c s,
      hasRead_renSig a b on rd x s, hasRead_renSig a b on rd y s]
/-- `hasRead_renSig` for a location. -/
theorem hasRead_renSig_loc (a b : String) (on : String → String) (rd : ReadsOf) :
    ∀ (l : Location) (s : StateLabel),
      Location.hasRead (Location.renSig a b on l) s rd =
        Location.hasRead l s (fun n => rd (keyRen a b on n))
  | .var _, s => by cases s <;> simp [Location.renSig, Location.hasRead]
  | .field .., _ | .elem .., _ => by simp [Location.renSig, Location.hasRead]
  | .stateAt e t, _ => by
    simp only [Location.renSig, Location.hasRead]; exact hasRead_renSig a b on rd e t
end

mutual
/-- Setting the metadata keeps whether an expression at a stamp reads a location that is not a
variable. -/
theorem hasRead_coreMd {rd : ReadsOf} : ∀ (e : Expr) (s : StateLabel),
    LocExpr.hasRead (Expr.coreMd e) s rd = LocExpr.hasRead e s rd
  | .const .., _ | .op .., _ | .bvar .., _ => by simp [Expr.coreMd, LocExpr.hasRead]
  | .read _ l _, s => by simp only [Expr.coreMd, LocExpr.hasRead]; exact hasRead_coreMd_loc l s
  | .abs _ _ _ e, s => by simp only [Expr.coreMd, LocExpr.hasRead]; exact hasRead_coreMd e s
  | .quant _ _ _ _ x y, s | .app _ x y, s | .eq _ x y, s => by
    simp only [Expr.coreMd, LocExpr.hasRead, hasRead_coreMd x s, hasRead_coreMd y s]
  | .ite _ c x y, s => by
    simp only [Expr.coreMd, LocExpr.hasRead, hasRead_coreMd c s, hasRead_coreMd x s,
      hasRead_coreMd y s]
/-- `hasRead_coreMd` for a location. -/
theorem hasRead_coreMd_loc {rd : ReadsOf} : ∀ (l : Location) (s : StateLabel),
    Location.hasRead (Location.coreMd l) s rd = Location.hasRead l s rd
  | .var _, s => by cases s <;> simp [Location.coreMd, Location.hasRead]
  | .field .., _ | .elem .., _ => by simp [Location.coreMd, Location.hasRead]
  | .stateAt e t, _ => by simp only [Location.coreMd, Location.hasRead]; exact hasRead_coreMd e t
end

/-- A signature map keeps whether a base command reads a location that is not a variable. -/
theorem cmdHasRead_sigCmd (a b : String) (on : String → String) (rd : ReadsOf)
    (c : Cmd CortexExpression) :
    cmdHasRead (sigCmd a b on c) rd = cmdHasRead c (fun n => rd (keyRen a b on n)) := by
  have h : ∀ e, LocExpr.hasRead (sigExpr a b on e) .current rd =
      LocExpr.hasRead e .current (fun n => rd (keyRen a b on n)) := fun e => by
    rw [sigExpr, hasRead_coreMd, hasRead_renSig]
  rcases c with ⟨x, t, e | _, md⟩ | ⟨l, e | _, md⟩ | ⟨y, e, md⟩ | ⟨y, e, md⟩ | ⟨y, e, md⟩ <;>
    simp [sigCmd, mapBaseCmd, mapExprOrNondet, cmdHasRead, rhsHasRead, h]

/-- A signature map keeps whether a base command writes a location that is not a variable. -/
theorem noLocWrite_sigCmd (a b : String) (on : String → String) (c : Cmd CortexExpression) :
    NoLocWrite (sigCmd a b on c) ↔ NoLocWrite c := by
  have hn : ∀ {c : Cmd CortexExpression}, (∀ l r md, c ≠ .set l r md) → NoLocWrite c :=
    fun h l r md e _ => h l r md e
  rcases c with ⟨x, t, e, md⟩ | ⟨l, e, md⟩ | ⟨y, e, md⟩ | ⟨y, e, md⟩ | ⟨y, e, md⟩
  · exact iff_of_true (hn (by simp [sigCmd, mapBaseCmd])) (hn nofun)
  · rcases l with x | ⟨r, f⟩ | ⟨x, i⟩ | ⟨e', l'⟩
    · exact iff_of_true (NoLocWrite.setVar _ _ _) (NoLocWrite.setVar _ _ _)
    · exact iff_of_false (fun h => h _ _ _ rfl rfl) (fun h => h _ _ _ rfl rfl)
    · exact iff_of_false (fun h => h _ _ _ rfl rfl) (fun h => h _ _ _ rfl rfl)
    · exact iff_of_false (fun h => h _ _ _ rfl rfl) (fun h => h _ _ _ rfl rfl)
  all_goals exact iff_of_true (hn (by simp [sigCmd, mapBaseCmd])) (hn nofun)

/-- The output's base command of related base commands reads a location that is not a variable
exactly when the input's does. -/
theorem BaseRel.cmdHasRead {k k' : Cmd CortexExpression} (h : BaseRel k k') (rd : ReadsOf) :
    cmdHasRead k' (fun n => rd (keyRen boxTy dynamicTy boxOp n)) = cmdHasRead k rd := by
  rw [← cmdHasRead_sigCmd boxTy dynamicTy boxOp rd k', h.1, cmdHasRead_sigCmd, keyRen_self]; rfl

/-- The output's base command of related base commands mentions no `$Dynamic`. -/
theorem BaseRel.noCon {k k' : Cmd CortexExpression} (h : BaseRel k k') :
    BaseHasNoCon dynamicTy k' := by
  rcases k' with ⟨x, t, e | _, md⟩ | ⟨x, e | _, md⟩ | _ | _ | _ <;> exact h.2

mutual
/-- Whether an expression that mentions no `d` reads a location depends on the read set only at
the operators and at the binder types that mention no `d`. -/
theorem hasRead_congr_of_hasCon {d : String} {rd rd' : ReadsOf}
    (ho : ∀ n, rd (.op n) = rd' (.op n))
    (hb : ∀ ty, ty.any (LMonoTy.hasCon d) = false → rd (.binder ty) = rd' (.binder ty)) :
    ∀ (e : Expr) (s : StateLabel), e.hasCon d = false →
      LocExpr.hasRead e s rd = LocExpr.hasRead e s rd'
  | .const .., _, _ | .bvar .., _, _ => rfl
  | .op _ o _, _, _ => by simp [LocExpr.hasRead, ho]
  | .read _ l _, s, h => by
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at h
    simp only [LocExpr.hasRead]; exact hasRead_congr_of_hasCon_loc ho hb l s h.2
  | .abs _ _ _ e, s, h => by
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at h
    simp only [LocExpr.hasRead]; exact hasRead_congr_of_hasCon ho hb e s h.2
  | .quant _ _ _ ty x y, s, h => by
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at h
    simp only [LocExpr.hasRead, hasRead_congr_of_hasCon ho hb x s h.1.2,
      hasRead_congr_of_hasCon ho hb y s h.2, hb ty h.1.1]
  | .app _ x y, s, h | .eq _ x y, s, h => by
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at h
    simp only [LocExpr.hasRead, hasRead_congr_of_hasCon ho hb x s h.1,
      hasRead_congr_of_hasCon ho hb y s h.2]
  | .ite _ c x y, s, h => by
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at h
    simp only [LocExpr.hasRead, hasRead_congr_of_hasCon ho hb c s h.1.1,
      hasRead_congr_of_hasCon ho hb x s h.1.2, hasRead_congr_of_hasCon ho hb y s h.2]
/-- `hasRead_congr_of_hasCon` for a location. -/
theorem hasRead_congr_of_hasCon_loc {d : String} {rd rd' : ReadsOf}
    (ho : ∀ n, rd (.op n) = rd' (.op n))
    (hb : ∀ ty, ty.any (LMonoTy.hasCon d) = false → rd (.binder ty) = rd' (.binder ty)) :
    ∀ (l : Location) (s : StateLabel), l.hasCon d = false →
      Location.hasRead l s rd = Location.hasRead l s rd'
  | .var _, s, _ => by cases s <;> rfl
  | .field .., _, _ | .elem .., _, _ => rfl
  | .stateAt e t, _, h => by
    simp only [Location.hasCon] at h
    simp only [Location.hasRead]; exact hasRead_congr_of_hasCon ho hb e t h
end

/-- The output's base command of related base commands writes no location that is not a variable
when the input's writes none. -/
theorem BaseRel.noLocWrite {k k' : Cmd CortexExpression} (h : BaseRel k k') (hn : NoLocWrite k) :
    NoLocWrite k' := by
  rw [← noLocWrite_sigCmd boxTy dynamicTy boxOp k', h.1, noLocWrite_sigCmd]
  exact hn

/-- What a base command of the output that mentions no `$Dynamic` reads with the calls of the
output's operators and binders is what it reads with those of the input, at the renamed read
keys (`keyRen`). -/
theorem CtxRen.cmdHasRead_sfReads {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ')
    {k' : Cmd CortexExpression} (hk : BaseHasNoCon dynamicTy k') :
    cmdHasRead k' Γ'.sfReads =
      cmdHasRead k' (fun n => Γ.sfReads (keyRen boxTy dynamicTy boxOp n)) := by
  have hs : Γ'.stateFunctions = Γ.stateFunctions := by
    have := congrArg UnorderedProgram.stateFunctions hc.readBack
    simpa only [sigCtx_stateFunctions] using this
  have ho : ∀ n, Γ'.sfReads (.op n) = Γ.sfReads (keyRen boxTy dynamicTy boxOp (.op n)) := by
    intro n
    simp only [keyRen, UnorderedProgram.sfReads]
    rw [← hc.stateFns.1.1 n]
    simp only [UnorderedProgram.findStateFunc?, hs]
  have hb : ∀ ty, ty.any (LMonoTy.hasCon dynamicTy) = false →
      Γ'.sfReads (.binder ty) = Γ.sfReads (keyRen boxTy dynamicTy boxOp (.binder ty)) := by
    intro ty hty
    have hE1 : ∀ t, ty = some t → Sem.eraseMono (sigCtx boxTy dynamicTy boxOp Γ')
        (sigTy boxTy dynamicTy t) = sigTy boxTy dynamicTy (Sem.eraseMono Γ' t) :=
      fun t ht => eraseMono_sig boxOp hc.names hc.mangle hc.sigStable t (by
        subst ht; simpa using hty)
    have hA1 : ∀ e, ty = some (.tcons "Array" [e]) → e.hasCon dynamicTy = false ∨
        boxTy = dynamicTy :=
      fun e ht => .inl (by subst ht; simpa [LMonoTy.hasCon, LMonoTy.hasCon.list] using hty)
    have h1 := binderTags_sig boxOp hc.names hc.readOps.2.2.2.2.2 (ty := ty) hE1 hA1
    have hid : sigTy boxTy boxTy = id := funext (sigTy_self boxTy)
    have hE2 : ∀ t, ty.map (sigTy boxTy dynamicTy) = some t →
        Sem.eraseMono (sigCtx boxTy boxTy id Γ) (sigTy boxTy boxTy t) =
          sigTy boxTy boxTy (Sem.eraseMono Γ t) :=
      fun t _ => by rw [hid, id, id, eraseMono_self id hc.namesId]
    have h2 := binderTags_sig id hc.namesId (readOpsKept_id boxTy Γ).2.2.2.2.2
      (ty := ty.map (sigTy boxTy dynamicTy)) hE2 (fun _ _ => .inr rfl)
    have h2' : binderTags (sigCtx boxTy boxTy id Γ) (ty.map (sigTy boxTy dynamicTy)) =
        binderTags Γ (ty.map (sigTy boxTy dynamicTy)) := by simpa [hid] using h2
    rw [hc.readBack, h2'] at h1
    have h3 : (binderTags Γ' ty).isSome =
        (binderTags Γ (ty.map (LMonoTy.renCon boxTy dynamicTy))).isSome := by
      have := congrArg Option.isSome h1
      simpa [sigTy] using this.symm
    have h4 : rangeReadsHeap Γ' ty =
        rangeReadsHeap Γ (ty.map (LMonoTy.renCon boxTy dynamicTy)) := by
      have hn : boxTy ≠ nullableName ∧ dynamicTy ≠ nullableName := by decide
      have e1 := rangeReadsHeap_sig boxOp hc.names hc.readOps.2.2.2.2.2 hc.sigStable hE1 hA1
        (.inr hn) (renCon_eq_stampTy_iff (by decide) (by decide)) nullOpsKept_boxOp fun _ p hp =>
          lowerRange_sig boxOp hc.names hc.stateFns.1 hc.stateFns.2 hc.mangle hc.sigStable
            hc.readOps (fun _ _ h => hc.fieldDeclDyn h) (.inr hn)
            (renCon_eq_stampTy_iff (by decide) (by decide))
            hc.constraintsDyn p (hasCon_rangeAtoms hc.constraintsDyn hp)
      have e2 := rangeReadsHeap_sig id hc.namesId (readOpsKept_id boxTy Γ).2.2.2.2.2
        (sigStable_refl boxTy Γ) hE2 (fun _ _ => .inr rfl) (.inl rfl)
        (fun t => by rw [LMonoTy.renCon_self]) nullOpsKept_id
        fun _ p _ => lowerRange_self id hc.namesId (sfOpsKept_id Γ)
          (readOpsKept_id boxTy Γ) p
      rw [hid, Option.map_id, id] at e2
      rw [← e1, hc.readBack, e2]
      rfl
    simp only [keyRen, UnorderedProgram.sfReads, h3, h4]
  have hr : ∀ e : Expr, e.hasCon dynamicTy = false → LocExpr.hasRead e .current Γ'.sfReads =
      LocExpr.hasRead e .current (fun n => Γ.sfReads (keyRen boxTy dynamicTy boxOp n)) :=
    fun e he => hasRead_congr_of_hasCon ho hb e .current he
  rcases k' with ⟨x, t, e | _, md⟩ | ⟨l, e | _, md⟩ | ⟨y, e, md⟩ | ⟨y, e, md⟩ | ⟨y, e, md⟩ <;>
    simp only [BaseHasNoCon] at hk <;> simp only [cmdHasRead, rhsHasRead]
  all_goals first | rfl | exact hr _ hk | exact hr _ hk.2

/-- The erasures of related base commands are related. -/
theorem CtxRen.eraseBase {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ') {k k' : Cmd CortexExpression}
    (h : BaseRel k k') : CBaseRel (eraseCmd Γ k) (eraseCmd Γ' k') := by
  have hk : BaseHasNoCon dynamicTy k' := by
    rcases k' with ⟨x, t, e | _, md⟩ | ⟨x, e | _, md⟩ | _ | _ | _ <;> exact h.2
  by_cases hw : NoLocWrite k
  · have hw' := h.noLocWrite hw
    refine ⟨by rw [eraseCmd_sig boxOp hc.names hc.stateFns.1 hc.stateFns.2 hc.mangle hc.sigStable
      hc.readOps (fun _ _ h => hc.fieldDeclDyn h) (by decide)
      (renCon_eq_stampTy_iff (by decide) (by decide)) nullOpsKept_boxOp hc.constraintsDyn _ hk
      hw', h.1,
      hc.readBack, ← eraseCmd_self id hc.namesId (sfOpsKept_id Γ) (readOpsKept_id boxTy Γ)
        nullOpsKept_id _ hw], ?_⟩
    have he := @CtxRen.hasCon_eraseExpr _ _ hc
    have ht : ∀ t, ltyHasCon dynamicTy t = false → ltyHasCon dynamicTy (eraseTy Γ' t) = false := by
      rintro ⟨vs, m⟩ hm
      exact hasCon_eraseMono (by decide) hc.constrainedDyn hm
    obtain ⟨-, h2⟩ := h
    rcases k' with ⟨x, t, e | _, md⟩ | ⟨l, e | _, md⟩ | ⟨l, e, md⟩ | ⟨l, e, md⟩ | ⟨l, e, md⟩ |
      ⟨l, e, md⟩
    all_goals first
      | (obtain ⟨x, rfl⟩ := hw'.set_var
         simp_all [CmdDynFree, CCmdDynFree, eraseCmd, eraseRhs])
      | simp_all [CmdDynFree, CCmdDynFree, eraseCmd, eraseRhs]
  · have hw' : ¬ NoLocWrite k' := fun h' => hw (by
      rw [← noLocWrite_sigCmd boxTy boxTy id k, ← h.1, noLocWrite_sigCmd]; exact h')
    obtain ⟨h1, -⟩ := h
    have hn : ∀ {c : Cmd CortexExpression}, (∀ l r md, c ≠ .set l r md) → NoLocWrite c :=
      fun h l r md e _ => h l r md e
    cases k with
    | set l e md =>
      cases k' with
      | set l' e' md' =>
        have hmd : md' = md := by
          simp only [sigCmd, mapBaseCmd, Cmd.set.injEq] at h1; exact h1.2.2
        subst hmd
        cases l with
        | var x => exact absurd (NoLocWrite.setVar _ _ _) hw
        | field r f | elem r f | stateAt r f =>
          cases l' with
          | var x' => exact absurd (NoLocWrite.setVar _ _ _) hw'
          | field r' f' | elem r' f' | stateAt r' f' =>
            exact ⟨by simp [eraseCmd, sigCCmd, sigCExpr, LExpr.renSig, LExpr.replaceMetadata,
              LConst.renCon], by simp [eraseCmd, CCmdDynFree, LExpr.hasCon, LConst.hasCon]⟩
      | _ => exact absurd (hn (by intro _ _ _ h; cases h)) hw'
    | _ => exact absurd (hn (by intro _ _ _ h; cases h)) hw

/-- Absent bindings of stores are related. -/
theorem StoreRen.none_iff {f : Fac} {σ σ' : Store} (hσ : StoreRen boxTy dynamicTy f σ σ')
    (x : Core.Expression.Ident) : σ' x = none ↔ σ x = none := by
  rcases option_rel_cases (hσ x) with ⟨h1, h2⟩ | ⟨v, v', h1, h2, -⟩ <;> simp [h1, h2]

/-- The views of related states are related. -/
theorem StRel.view {s s' : CState} (hs : StRel s s') :
    StoreRen boxTy dynamicTy s.env.factory s.view s'.view := by
  intro x
  simp only [CState.view]
  split
  · exact .some hs.heap
  · exact hs.store x

/-- **A base command of the input is simulated by the related command of the output.** -/
theorem CtxRen.base_sim {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ') {s s' s₁ : CState}
    (hs : StRel s s') {k : Cmd CortexExpression} {c' : IRCmd} (hk : CmdRel (.cmd k) c')
    {evs : Trace Core.Expression} (h1 : EvalCState s.env.factory s (eraseCmd Γ k) s₁ evs)
    (h2 : ∀ x v, s₁.env.store x = some v → s.env.store x ≠ some v →
      WriteSafe s.env.factory s.heap v) (hr : (eraseCmd Γ k).readsHeap = false)
    (hn : NoLocWrite k) (hrd : cmdHasRead k Γ.sfReads = false ∨ s.env.store heapIdent ≠ none) :
    ∃ s₁' evs', EvalIRCmd Γ' s' c' s₁' evs' ∧ StRel s₁ s₁' ∧ EvRel evs evs' := by
  obtain ⟨k', rfl, hk'⟩ := cmdRel_cmd hk
  obtain ⟨σ₁, he, rfl⟩ := evalCState_iff.1 h1
  have hkb := hc.eraseBase hk'
  obtain ⟨σ₁', evs', h3, hσ₁, hev⟩ := baseCmd_sim hs.fac hs.store hkb he
  exact ⟨_, _, .baseState (evalCState_iff.2 ⟨σ₁', h3, rfl⟩)
    (safeWrites_ren hs.fac hs.store hσ₁ hs.heap h2) ((readsHeap_rel hkb).trans hr)
    (hk'.noLocWrite hn)
    (by rw [hc.cmdHasRead_sfReads hk'.noCon, hk'.cmdHasRead]
        exact hrd.imp id fun h h' => h ((hs.store.none_iff _).1
        h')),
    ⟨hs.fac, hσ₁, hs.heap, hs.tags, hs.exn, hs.times⟩, hev⟩

/-- **A base command of the input that reads a location that is not a variable is simulated by the
related command of the output**, in the views of the states. -/
theorem CtxRen.baseHeap_sim {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ') {s s' : CState}
    (hs : StRel s s') {k : Cmd CortexExpression} {c' : IRCmd} (hk : CmdRel (.cmd k) c')
    {σ₁ : Store} {evs : Trace Core.Expression} (hrd : cmdHasRead k Γ.sfReads = true)
    (hnone : s.env.store heapIdent = none)
    (h1 : EvalCmdE Core.Expression s.env.factory s.view (eraseCmd Γ k) σ₁ evs)
    (h2 : ∀ x v, σ₁ x = some v → s.view x ≠ some v → WriteSafe s.env.factory s.heap v)
    (hn : NoLocWrite k) (hr : (eraseCmd Γ k).readsHeap = false) :
    ∃ s₁' evs', EvalIRCmd Γ' s' c' s₁' evs' ∧
      StRel { s with env := { s.env with store := s.unview σ₁ } } s₁' ∧ EvRel evs evs' := by
  obtain ⟨k', rfl, hk'⟩ := cmdRel_cmd hk
  have hkb := hc.eraseBase hk'
  obtain ⟨σ₁', evs', h3, hσ₁, hev⟩ := baseCmd_sim hs.fac hs.view hkb h1
  refine ⟨_, _, .baseHeap (by rw [hc.cmdHasRead_sfReads hk'.noCon, hk'.cmdHasRead]; exact hrd)
      ((hs.store.none_iff _).2 hnone) h3
    (safeWrites_ren hs.fac hs.view hσ₁ hs.heap h2) (hk'.noLocWrite hn)
    ((readsHeap_rel hkb).trans hr), ⟨hs.fac, fun x => ?_, hs.heap, hs.tags, hs.exn, hs.times⟩, hev⟩
  dsimp only [CState.unview]
  split
  · exact hs.store x
  · exact hσ₁ x

/-- Binding `$heap` to related heaps where related stores do not bind it gives related stores. -/
theorem storeRen_heapStore {f : Fac} {σ σ' : Store} (hσ : StoreRen boxTy dynamicTy f σ σ')
    {h h' : SemValue} (hh : ValRen boxTy dynamicTy f.model.tcInterp h h') :
    StoreRen boxTy dynamicTy f (heapStore σ h) (heapStore σ' h') := by
  intro x
  simp only [heapStore]
  rcases option_rel_cases (hσ x) with ⟨h1, h2⟩ | ⟨v, v', h1, h2, hv⟩
  · rw [h1, h2]
    split
    · exact .some hh
    · exact .none
  · rw [h1, h2]
    exact .some hv

/-- Binding `$heap` to related heaps where related stores do not bind it gives related stores. -/
theorem storeRen_bindHeap {f : Fac} {σ σ' : Store} (hσ : StoreRen boxTy dynamicTy f σ σ')
    {h h' : SemValue} (hh : ValRen boxTy dynamicTy f.model.tcInterp h h') :
    StoreRen boxTy dynamicTy f (bindHeap σ h) (bindHeap σ' h') := by
  intro x
  simp only [bindHeap]
  split
  · rcases option_rel_cases (hσ x) with ⟨h1, h2⟩ | ⟨v, v', h1, h2, hv⟩ <;> rw [h1, h2]
    · exact .some hh
    · exact .some hv
  · exact hσ x

/-- A check of the input that reads `$heap` is simulated by the related check of the output. -/
theorem CtxRen.check_sim {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ') {s s' : CState}
    (hs : StRel s s') {k : Cmd CortexExpression} {c' : IRCmd} (hk : CmdRel (.cmd k) c')
    {σ : Store} {evs : Trace Core.Expression} (hr : (eraseCmd Γ k).readsHeap = true)
    (h1 : EvalCmdE Core.Expression s.env.factory (s.checkStore (heapStore s.env.store s.heap))
      (eraseCmd Γ k) σ evs) :
    ∃ evs', EvalIRCmd Γ' s' c' s' evs' ∧ EvRel evs evs' := by
  obtain ⟨k', rfl, hk'⟩ := cmdRel_cmd hk
  have hkb := hc.eraseBase hk'
  obtain ⟨σ₁', evs', h3, -, hev⟩ :=
    baseCmd_sim hs.fac (hs.checkStore (storeRen_heapStore hs.store hs.heap)) hkb h1
  exact ⟨_, .check ((readsHeap_rel hkb).trans hr) h3, hev⟩

/-- An expression its renaming keeps, and that mentions no `$Dynamic`, is related to itself. -/
theorem ExprRel.of_fixed {e : Expr} (h : Expr.renSig boxTy dynamicTy boxOp e = e)
    (hd : Expr.hasCon dynamicTy e = false) : ExprRel e e :=
  ⟨by simp only [sigExpr, h, Expr.renSig_self], hd⟩

/-- A Core term its renaming keeps, and that mentions no `$Dynamic`, is related to itself. -/
theorem CExprRel.of_fixed {e : CExpr} (h : e.renSig boxTy dynamicTy boxOp = e)
    (hd : e.hasCon dynamicTy = false) : CExprRel e e :=
  ⟨by simp only [sigCExpr, h, LExpr.renSig_self], hd⟩

/-- The type renamed back is `$Composite` exactly when the type is. -/
theorem renCon_eq_compositeTy {t : LMonoTy} (ht : t.hasCon dynamicTy = false) :
    t.renCon boxTy dynamicTy = compositeTy ↔ t = compositeTy := by
  refine ⟨fun h => LMonoTy.renCon_inj ht (by decide) (h.trans renCon_compositeTy.symm), ?_⟩
  rintro rfl
  exact renCon_compositeTy

/-- A type with a safety fact mentions no `$Dynamic` and the renaming keeps it. -/
theorem fixed_of_hasSafeT {t : LMonoTy} (h : hasSafeT t = true) :
    t.hasCon dynamicTy = false ∧ t.renCon boxTy dynamicTy = t := by
  simp only [hasSafeT, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · decide
  · rcases isNullableTy_cases h with rfl | rfl <;> decide

/-- The renaming keeps whether a type that mentions no `$Dynamic` is nullable. -/
theorem isNullableTy_renCon {t : LMonoTy} (ht : t.hasCon dynamicTy = false) :
    isNullableTy (t.renCon boxTy dynamicTy) = isNullableTy t := by
  have key : ∀ s, isNullableTy s = true →
      s.hasCon dynamicTy = false ∧ s.renCon boxTy dynamicTy = s := fun s hs =>
    fixed_of_hasSafeT (by simp [hasSafeT, hs])
  cases h : isNullableTy t
  · refine Bool.eq_false_iff.2 fun h' => ?_
    obtain ⟨h1, h2⟩ := key _ h'
    rw [LMonoTy.renCon_inj ht h1 h2.symm, h'] at h
    cases h
  · rw [(key t h).2, h]

/-- The renaming keeps whether a type that mentions no `$Dynamic` has a safety fact. -/
theorem hasSafeT_renCon {t : LMonoTy} (ht : t.hasCon dynamicTy = false) :
    hasSafeT (t.renCon boxTy dynamicTy) = hasSafeT t := by
  simp only [hasSafeT, isNullableTy_renCon ht]
  exact congrArg (· || _)
    (Bool.eq_iff_iff.2 (by rw [beq_iff_eq, beq_iff_eq, renCon_eq_compositeTy ht]))

/-- A Boolean is related to the same Boolean of the pulled-back interpretation. -/
theorem valRen_ofBool {tc : TyConstrInterp} (x : Bool) :
    ValRen boxTy dynamicTy tc (SemValue.ofBool tc x)
      (SemValue.ofBool (pullTc boxTy dynamicTy tc) x) :=
  ⟨rfl, rfl, rfl, by simp [SemValue.ofBool, LSort.renCon, LSort.renCon.map, boxTy], .rfl⟩

/-- No composite is a subtype of a name that is no composite's parent and not the composite. -/
theorem isSubtype_eq_false {Γ : UnorderedProgram} {n sub : TypeName}
    (hp : ∀ c ∈ Γ.composites, ∀ p ∈ c.extending, p ≠ n) (hs : sub ≠ n) :
    Γ.isSubtype sub n = false := by
  have hg : ∀ fuel (l : List TypeName), (∀ y ∈ l, y ≠ n) →
      UnorderedProgram.isSubtype.go Γ n fuel l = false := by
    intro fuel
    induction fuel with
    | zero => intro l _; rfl
    | succ fuel ih =>
      intro l hl
      cases l with
      | nil => rfl
      | cons x xs =>
        simp only [UnorderedProgram.isSubtype.go, Bool.or_eq_false_iff]
        refine ⟨?_, ih _ fun y hy => ?_⟩
        · exact Bool.eq_false_iff.2 fun h => hl n (by simpa using h) rfl
        · obtain ⟨z, -, hz⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 hy)
          simp only [UnorderedProgram.parents, UnorderedProgram.findComposite?] at hz
          cases hc : Γ.composites.find? (·.name == z) with
          | none => simp [hc] at hz
          | some c =>
            simp only [hc, Option.map_some, Option.getD_some] at hz
            exact hp c (List.mem_of_find?_eq_some hc) y hz
  exact hg _ [sub] (by simpa using hs)

/-- The class of a value is the name of a composite. -/
theorem semDynType_mem {Γ : UnorderedProgram} {f : Fac} {v : SemValue} {t : TypeName}
    (h : Sem.semDynType Γ f v = some t) : ∃ c ∈ Γ.composites, c.name = t := by
  simp only [Sem.semDynType, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c, List.mem_of_find?_eq_some hc, rfl⟩

/-! ## Types of values and subtyping -/

/-- Subtyping in a context without covariant arrays and without parents of arrays: an array type
is a subtype of itself only, and a type name of another by the composites. -/
theorem isSubtypeTy_plain {X : UnorderedProgram} (h1 : X.covariantArrays = false)
    (h2 : X.arrayParents = []) (S T : LMonoTy) :
    X.isSubtypeTy S T = (match S, T with
      | .tcons "Array" [s], .tcons "Array" [t] => s == t
      | .tcons s [], .tcons t [] => X.isSubtype s t
      | _, _ => false) := by
  unfold UnorderedProgram.isSubtypeTy
  generalize ((X.constrained.filterMap (·.component)).map arrayDepth).sum = k
  rcases S with _ | ⟨n, _ | ⟨s, _ | ⟨s', ss⟩⟩⟩ | _ <;>
    rcases T with _ | ⟨m, _ | ⟨t, _ | ⟨t', ts⟩⟩⟩ | _
  all_goals (try by_cases hn : n = "Array")
  all_goals (try by_cases hm : m = "Array")
  all_goals (try subst hn)
  all_goals (try subst hm)
  all_goals (cases k <;>
    simp_all [UnorderedProgram.isSubtypeTy.go, arrayDepth, Nat.add_right_comm _ 1])

/-- A name that no composite has is a subtype of itself only. -/
theorem isSubtype_of_not_comp {X : UnorderedProgram} {n : TypeName}
    (hn : ∀ c ∈ X.composites, c.name ≠ n) (m : TypeName) : X.isSubtype n m = decide (m = n) := by
  have hp : X.parents n = [] := by
    simp only [UnorderedProgram.parents, UnorderedProgram.findComposite?]
    cases h : X.composites.find? (·.name == n) with
    | none => rfl
    | some c => exact absurd (by simpa using List.find?_some h) (hn c (List.mem_of_find?_eq_some h))
  simp only [UnorderedProgram.isSubtype]
  cases hl : X.composites.length with
  | zero => simp [UnorderedProgram.isSubtype.go]
  | succ l => cases l <;> simp [UnorderedProgram.isSubtype.go, hp, List.eraseDups]

/-- `boxSwapTy` is injective. -/
theorem boxSwapTy_inj {s t : LMonoTy} (h : boxSwapTy s = boxSwapTy t) : s = t := by
  rw [← boxSwapTy_boxSwapTy s, h, boxSwapTy_boxSwapTy]

/-- `boxSwapTy` keeps the equality of types. -/
theorem boxSwapTy_beq (s t : LMonoTy) : (boxSwapTy s == boxSwapTy t) = (s == t) := by
  by_cases h : s = t
  · simp [h]
  · rw [beq_false_of_ne h]
    exact beq_false_of_ne fun e => h (boxSwapTy_inj e)

/-- `boxSwapName` is injective. -/
theorem boxSwapName_inj {n m : String} (h : boxSwapName n = boxSwapName m) : n = m := by
  rw [← boxSwapName_boxSwapName n, h, boxSwapName_boxSwapName]

/-- A type that mentions neither `$Box` nor `$Dynamic` is kept by `boxSwapTy`. -/
theorem boxSwapTy_of_free {t : LMonoTy} (hb : t.hasCon boxTy = false)
    (hd : t.hasCon dynamicTy = false) : boxSwapTy t = t := by
  rw [boxSwapTy_eq_renCon t hd, LMonoTy.renCon_of_hasCon t hb]

/-- Subtyping between composites is kept by exchanging `$Box` and `$Dynamic`, when no
composite and no parent is named either. -/
theorem isSubtype_swapName {X : UnorderedProgram} (hX : NamesFree boxTy dynamicTy X)
    (n m : TypeName) : X.isSubtype (boxSwapName n) (boxSwapName m) = X.isSubtype n m := by
  have hnc : ∀ x, x = boxTy ∨ x = dynamicTy → ∀ c ∈ X.composites, c.name ≠ x := by
    rintro x (rfl | rfl) c hc <;> simp [hX.composites c hc]
  have hsw : ∀ x, x = boxTy ∨ x = dynamicTy → boxSwapName x = boxTy ∨ boxSwapName x = dynamicTy := by
    rintro x (rfl | rfl) <;> simp [boxSwapName, boxTy, dynamicTy]
  have hfix : ∀ x, ¬ (x = boxTy ∨ x = dynamicTy) → boxSwapName x = x := by
    intro x hx; simp only [not_or] at hx; simp [boxSwapName, hx.1, hx.2]
  by_cases hn : n = boxTy ∨ n = dynamicTy
  · rw [isSubtype_of_not_comp (hnc _ (hsw n hn)), isSubtype_of_not_comp (hnc n hn)]
    exact decide_eq_decide.2 ⟨fun h => boxSwapName_inj h, fun h => h ▸ rfl⟩
  · rw [hfix n hn]
    by_cases hm : m = boxTy ∨ m = dynamicTy
    · have hfalse : ∀ x, x = boxTy ∨ x = dynamicTy → X.isSubtype n x = false := by
        rintro x hx
        refine isSubtype_eq_false (fun c hc p hp e => ?_) (fun e => hn (e ▸ hx))
        rcases hx with rfl | rfl
        · exact (hX.parents c hc p hp).1 e
        · exact (hX.parents c hc p hp).2 e
      rw [hfalse _ (hsw m hm), hfalse m hm]
    · rw [hfix m hm]

/-- Subtyping is kept by exchanging `$Box` and `$Dynamic` in both types, in a context without
covariant arrays and without parents of arrays in which no composite and no parent is named
either. -/
theorem isSubtypeTy_swap {X : UnorderedProgram} (h1 : X.covariantArrays = false)
    (h2 : X.arrayParents = []) (hX : NamesFree boxTy dynamicTy X) (S T : LMonoTy) :
    X.isSubtypeTy (boxSwapTy S) (boxSwapTy T) = X.isSubtypeTy S T := by
  rw [isSubtypeTy_plain h1 h2, isSubtypeTy_plain h1 h2]
  rcases S with _ | ⟨n, _ | ⟨s, _ | ⟨s', ss⟩⟩⟩ | _ <;>
    rcases T with _ | ⟨m, _ | ⟨t, _ | ⟨t', ts⟩⟩⟩ | _
  all_goals (try by_cases hn : n = "Array")
  all_goals (try by_cases hm : m = "Array")
  all_goals (try subst hn)
  all_goals (try subst hm)
  all_goals simp_all [boxSwapTy, boxSwapTy.map, isSubtype_swapName hX, boxSwapTy_beq]

/-- The type of a value is a class, a composite, or an array type. -/
theorem semDynTy_cases {Γ : UnorderedProgram} {f : Fac} {v : SemValue} {d : LMonoTy}
    (h : Sem.semDynTy Γ f v = some d) :
    (∃ c ∈ Γ.composites, d = tcon c.name) ∨ ∃ t, d = arrayTy t := by
  simp only [Sem.semDynTy] at h
  split at h
  · rename_i c hc
    obtain ⟨c', hc', rfl⟩ := semDynType_mem hc
    exact .inl ⟨c', hc', (Option.some.inj h).symm⟩
  · split at h
    · exact .inr ⟨_, (Option.some.inj h).symm⟩
    · cases h

namespace CtxRen

variable {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ')
include hc

/-- The contexts have the same subtype relation of composites. -/
theorem isSubtype_eq : Γ'.isSubtype = Γ.isSubtype :=
  hc.shape (·.isSubtype) fun a b on X => isSubtype_sig a b on X

/-- The contexts have the same subtype relation. -/
theorem isSubtypeTy_eq (S T : LMonoTy) : Γ'.isSubtypeTy S T = Γ.isSubtypeTy S T := by
  obtain ⟨h1, h2, h1', h2'⟩ := hc.arraysPlain
  rw [isSubtypeTy_plain h1' h2', isSubtypeTy_plain h1 h2, hc.isSubtype_eq]

/-- Subtyping in the output is subtyping in the input with `$Box` and `$Dynamic` exchanged. -/
theorem isSubtypeTy_swap (S T : LMonoTy) :
    Γ'.isSubtypeTy S T = Γ.isSubtypeTy (boxSwapTy S) (boxSwapTy T) := by
  rw [hc.isSubtypeTy_eq, Cortex.LowerDynamic.isSubtypeTy_swap hc.arraysPlain.1 hc.arraysPlain.2.1
    hc.names₀]

/-- Subtyping of a class or an array type to a type name in the output is subtyping in the
input of that type with `$Box` and `$Dynamic` exchanged. -/
theorem isSubtypeTy_name {d : LMonoTy}
    (hd : (∃ c ∈ Γ'.composites, d = tcon c.name) ∨ ∃ t, d = arrayTy t) (n : TypeName) :
    Γ'.isSubtypeTy d (.tcons n []) = Γ.isSubtypeTy (boxSwapTy d) (.tcons n []) := by
  obtain ⟨h1, h2, -, -⟩ := hc.arraysPlain
  rw [hc.isSubtypeTy_swap]
  rcases hd with ⟨c, hcm, rfl⟩ | ⟨t, rfl⟩
  · have hcn := hc.names.composites c hcm
    have hs : boxSwapTy (tcon c.name) = tcon c.name := by
      simp [tcon, boxSwapTy, boxSwapTy.map, boxSwapName, hcn.1, hcn.2]
    rw [hs, isSubtypeTy_plain h1 h2, isSubtypeTy_plain h1 h2]
    simp only [tcon, boxSwapTy, boxSwapTy.map, ↓reduceIte]
    by_cases hn : n = boxTy ∨ n = dynamicTy
    · have hc0 : c.name ≠ boxTy ∧ c.name ≠ dynamicTy := by
        have := hc.compNames
        have hm : c.name ∈ Γ.composites.map (·.name) := this ▸ List.mem_map_of_mem hcm
        obtain ⟨c₀, hc₀, he⟩ := List.mem_map.1 hm
        exact he ▸ hc.names₀.composites c₀ hc₀
      have hfalse : ∀ x, x = boxTy ∨ x = dynamicTy → Γ.isSubtype c.name x = false := by
        rintro x hx
        refine isSubtype_eq_false (fun c' hc' p hp e => ?_) (fun e => ?_)
        · rcases hx with rfl | rfl
          · exact (hc.names₀.parents c' hc' p hp).1 e
          · exact (hc.names₀.parents c' hc' p hp).2 e
        · rcases hx with rfl | rfl
          · exact hc0.1 e
          · exact hc0.2 e
      have hsn : boxSwapName n = boxTy ∨ boxSwapName n = dynamicTy := by
        rcases hn with rfl | rfl <;> simp [boxSwapName, boxTy, dynamicTy]
      simp only [hfalse _ hsn, hfalse _ hn]
    · simp only [not_or] at hn
      simp [boxSwapName, hn.1, hn.2]
  · rw [isSubtypeTy_plain h1 h2, isSubtypeTy_plain h1 h2]
    simp [arrayTy, boxSwapTy, boxSwapTy.map]

/-- A virtual call on a class or an array type of the output dispatches as the input's call on
that type with `$Box` and `$Dynamic` exchanged. -/
theorem dispatchTy {d : LMonoTy}
    (hd : (∃ c ∈ Γ'.composites, d = tcon c.name) ∨ ∃ t, d = arrayTy t) (owner : TypeName)
    (m : String) : Γ.dispatch owner m (boxSwapTy d) = Γ'.dispatch owner m d := by
  have ht : Γ'.dispatchTargets = Γ.dispatchTargets :=
    hc.shape (·.dispatchTargets) fun a b on X => dispatchTargets_sig a b on X
  simp only [UnorderedProgram.dispatch, ht, hc.isSubtypeTy_name hd]

/-- An exception of a class or an array type of the output has the handler of the input's
exception of that type with `$Box` and `$Dynamic` exchanged. -/
theorem handlerTy {d : LMonoTy}
    (hd : (∃ c ∈ Γ'.composites, d = tcon c.name) ∨ ∃ t, d = arrayTy t) (bd : Body) (l : Label) :
    bd.handlerFor? Γ l (boxSwapTy d) = bd.handlerFor? Γ' l d := by
  simp only [Body.handlerFor?, Handler.catches, hc.isSubtypeTy_name hd]

/-- The components of the constrained types of a name in the contexts. -/
private theorem component_eq (n : TypeName) :
    (Γ'.constrained.find? (fun k : ConstrainedDecl => k.name == n)).bind (·.component) =
      (Γ.constrained.find? (fun k : ConstrainedDecl => k.name == n)).bind (·.component) :=
  hc.shape (fun X => (X.constrained.find? (fun k : ConstrainedDecl => k.name == n)).bind
    (·.component)) fun a b on X => by
    simp only [sigCtx, List.find?_map, Option.bind_map]
    rfl

/-- The component of an element type of the input, with `$Box` and `$Dynamic` exchanged, is the
output's with them exchanged. -/
theorem componentOf_swap (e : LMonoTy) :
    Γ.componentOf (boxSwapTy e) = boxSwapTy (Γ'.componentOf e) := by
  have hof : ∀ X : UnorderedProgram, ∀ t, X.componentOf t =
      ((match t with
        | .tcons n [] => (X.constrained.find? (fun k : ConstrainedDecl => k.name == n)).bind
          (·.component)
        | _ => none).getD t) := by
    intro X t
    simp only [UnorderedProgram.componentOf, UnorderedProgram.component?]
    rcases t with _ | ⟨n, _ | _⟩ | _ <;> simp only [Option.map_none, Option.getD_none]
    cases (X.constrained.find? (fun k : ConstrainedDecl => k.name == n)) with
    | none => rfl
    | some c => cases c.component <;> simp [Function.comp_def]
  have hnone : ∀ X : UnorderedProgram, (∀ k ∈ X.constrained, k.name ≠ boxTy ∧ k.name ≠ dynamicTy) →
      ∀ x, (x = boxTy ∨ x = dynamicTy) →
        X.constrained.find? (fun k : ConstrainedDecl => k.name == x) = none := by
    intro X hX x hx
    refine List.find?_eq_none.2 fun k hk => ?_
    have := hX k hk
    rcases hx with rfl | rfl <;> simp [this.1, this.2]
  rw [hof, hof]
  rcases e with _ | ⟨n, _ | ⟨y, ys⟩⟩ | _
  · rfl
  · by_cases hn : n = boxTy ∨ n = dynamicTy
    · have hsn : boxSwapName n = boxTy ∨ boxSwapName n = dynamicTy := by
        rcases hn with rfl | rfl <;> simp [boxSwapName, boxTy, dynamicTy]
      simp only [boxSwapTy, boxSwapTy.map, ↓reduceIte, hnone Γ hc.names₀.constrained _ hsn,
        hnone Γ' hc.names.constrained _ hn, Option.bind_none, Option.getD_none]
    · have hfix : boxSwapName n = n := by
        simp only [not_or] at hn; simp [boxSwapName, hn.1, hn.2]
      simp only [boxSwapTy, boxSwapTy.map, ↓reduceIte, hfix, ← hc.component_eq]
      cases hk : Γ'.constrained.find? (fun k : ConstrainedDecl => k.name == n) with
      | none => simp [boxSwapTy, boxSwapTy.map, hfix]
      | some k =>
        cases hm : k.component with
        | none => simp [hm, boxSwapTy, boxSwapTy.map, hfix]
        | some m =>
          have := hc.components k (List.mem_of_find?_eq_some hk) m hm
          simp [hm, boxSwapTy_of_free this.1 this.2]
  · simp [boxSwapTy, boxSwapTy.map]
  · rfl

end CtxRen

/-! ## Defaults and array types -/

/-- Lists whose images are equal, the second's elements satisfying `P`, are related pointwise
by the equation of the images and `P`. -/
theorem rel₂_of_map_eq {α β γ : Type _} {g : α → γ} {g' : β → γ} {P : β → Prop} :
    ∀ {l : List α} {l' : List β}, l'.map g' = l.map g → (∀ x ∈ l', P x) →
      List.Rel₂ (fun a b => g' b = g a ∧ P b) l l'
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | a :: l, b :: l', h, hp => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .cons ⟨h.1, hp b (.head _)⟩ (rel₂_of_map_eq h.2 fun x hx => hp x (.tail _ hx))

/-- A signature map from a sort to itself keeps the names of field casts. -/
theorem mangleStable_self (Γ : UnorderedProgram) : MangleStable boxTy boxTy Γ :=
  fun _ _ h => absurd (by simp [sigTy, LMonoTy.renCon_self]) h

/-- A renaming keeps whether a type is an array type. -/
theorem arrayElem_renCon (a b : String) (t : LMonoTy) :
    arrayElem? (t.renCon a b) = (arrayElem? t).map (LMonoTy.renCon a b) := by
  rcases t with _ | ⟨n, args⟩ | _
  · rfl
  · rw [LMonoTy.renCon_tcons]
    have hm : ∀ m (l : List LMonoTy), arrayElem? (.tcons m l) =
        if m = "Array" ∧ l.length = 1 then l.head? else none := by
      intro m l
      unfold arrayElem?
      split
      · rename_i h; simp only [LMonoTy.tcons.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp
      · rename_i h
        rcases l with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> simp_all
    rw [hm, hm]
    by_cases ha : args = [] ∧ n = a
    · obtain ⟨rfl, rfl⟩ := ha; simp
    · rw [ite_eq_right_iff.2 (fun h => absurd h ha)]
      rcases args with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> by_cases hn : n = "Array" <;> simp [hn]
  · rfl

mutual
/-- The array types a renamed type mentions are those it mentions, renamed. -/
theorem monoArrayTys_renCon (a b : String) :
    (t : LMonoTy) → monoArrayTys (t.renCon a b) = (monoArrayTys t).map (LMonoTy.renCon a b)
  | .tcons n args => by
    rw [LMonoTy.renCon_tcons]
    simp only [monoArrayTys, List.map_append, monoArrayTysList_renCon a b args]
    rw [← LMonoTy.renCon_tcons, arrayElem_renCon]
    cases arrayElem? (.tcons n args) <;> simp [LMonoTy.renCon_tcons]
  | .bitvec _ => rfl
  | .ftvar _ => rfl
/-- `monoArrayTys_renCon` on a list. -/
theorem monoArrayTysList_renCon (a b : String) :
    (ts : List LMonoTy) →
      monoArrayTysList (ts.map (LMonoTy.renCon a b)) = (monoArrayTysList ts).map (LMonoTy.renCon a b)
  | [] => rfl
  | t :: ts => by
    simp only [List.map_cons, monoArrayTysList, List.map_append, monoArrayTys_renCon a b t,
      monoArrayTysList_renCon a b ts]
end

mutual
/-- The array types a type mentions mention no constructor the type does not. -/
theorem hasCon_monoArrayTys {d : String} :
    (t : LMonoTy) → t.hasCon d = false → ∀ u ∈ monoArrayTys t, u.hasCon d = false
  | .tcons n args, h, u, hu => by
    simp only [monoArrayTys, List.mem_append] at hu
    rcases hu with hu | hu
    · split at hu
      · simp only [List.mem_singleton] at hu; exact hu ▸ h
      · cases hu
    · simp only [LMonoTy.hasCon, Bool.or_eq_false_iff] at h
      exact hasCon_monoArrayTysList args h.2 u hu
  | .bitvec _, _, _, hu | .ftvar _, _, _, hu => by cases hu
/-- `hasCon_monoArrayTys` on a list. -/
theorem hasCon_monoArrayTysList {d : String} :
    (ts : List LMonoTy) → LMonoTy.hasCon.list d ts = false → ∀ u ∈ monoArrayTysList ts, u.hasCon d = false
  | [], _, _, hu => by cases hu
  | t :: ts, h, u, hu => by
    simp only [LMonoTy.hasCon.list, Bool.or_eq_false_iff] at h
    simp only [monoArrayTysList, List.mem_append] at hu
    rcases hu with hu | hu
    · exact hasCon_monoArrayTys t h.1 u hu
    · exact hasCon_monoArrayTysList ts h.2 u hu
end

/-- The array types of a context, `arrayTys` with its duplicates. -/
def arrayTysL (Γ : UnorderedProgram) : List LMonoTy :=
  Γ.composites.flatMap (fun c => tysArrayTys (c.fields.map (·.ty))) ++
    Γ.constrained.flatMap (fun c => tysArrayTys [c.base]) ++
    tysArrayTys (Γ.globals.map (·.2)) ++ Γ.procedures.flatMap procArrayTys

/-- An array type of a context is one of `arrayTysL`. -/
theorem mem_arrayTys {Γ : UnorderedProgram} {u : LMonoTy} : u ∈ arrayTys Γ ↔ u ∈ arrayTysL Γ :=
  List.mem_eraseDups

section Sig

variable (a b : String) (on : String → String)

/-- The array types of renamed type schemes are theirs renamed. -/
theorem tysArrayTys_sig (ts : List LTy) :
    tysArrayTys (ts.map (sigLTy a b)) = (tysArrayTys ts).map (sigTy a b) := by
  simp only [tysArrayTys, List.flatMap_map, List.map_flatMap]
  congr 1
  funext t
  obtain ⟨vs, m⟩ := t
  simp [sigLTy, mapLTyTys, sigTy, monoArrayTys_renCon]

/-- The array types of a command after a signature map are its array types renamed. -/
theorem cmdArrayTys_sig (c : IRCmd) :
    cmdArrayTys (sigIRCmd a b on c) = (cmdArrayTys c).map (sigTy a b) := by
  cases c with
  | cmd k =>
    cases k with
    | init x ty e md =>
      obtain ⟨vs, m⟩ := ty
      simp [sigIRCmd, mapCmd, mapBaseCmd, cmdArrayTys, baseArrayTys, sigLTy, mapLTyTys, sigTy,
        monoArrayTys_renCon]
    | _ => simp [sigIRCmd, mapCmd, mapBaseCmd, cmdArrayTys, baseArrayTys]
  | instanceOf x o ty md =>
    obtain ⟨vs, m⟩ := ty
    simp [sigIRCmd, mapCmd, cmdArrayTys, sigLTy, mapLTyTys, sigTy, monoArrayTys_renCon]
  | newArray x ty l md | readElem x arr i ty md | writeElem arr i v ty md =>
    obtain ⟨vs, m⟩ := ty
    simp [sigIRCmd, mapCmd, cmdArrayTys, sigLTy, mapLTyTys, sigTy, monoArrayTys_renCon, arrayTy,
      LMonoTy.renCon_tcons]
  | _ => simp [sigIRCmd, mapCmd, cmdArrayTys]

/-- The array types of a body after a signature map are its array types renamed. -/
theorem bodyArrayTys_sig (bd : Body) :
    bodyArrayTys (sigBody a b on bd) = (bodyArrayTys bd).map (sigTy a b) := by
  simp only [bodyArrayTys, sigBody, mapBody, mapBlock, List.flatMap_map, List.map_flatMap]
  congr 1; funext lb
  generalize lb.2.cmds = cs
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil, ih, cmdArrayTys_sig]

/-- The array types of a procedure after a signature map are its array types renamed. -/
theorem procArrayTys_sig (p : Procedure) :
    procArrayTys (sigProc a b on p) = (procArrayTys p).map (sigTy a b) := by
  have hi := tysArrayTys_sig a b (p.inputs.map (·.2))
  have ho := tysArrayTys_sig a b (p.outputs.map (·.2))
  simp only [List.map_map] at hi ho
  cases hb : p.body <;>
    simp [procArrayTys, sigProc, hb, List.map_map, Function.comp_def, bodyArrayTys_sig] <;>
    simp_all [Function.comp_def]

/-- The array types of a context after a signature map are its array types renamed. -/
theorem arrayTysL_sig (X : UnorderedProgram) :
    arrayTysL (sigCtx a b on X) = (arrayTysL X).map (sigTy a b) := by
  have hg := tysArrayTys_sig a b (X.globals.map (·.2))
  simp only [List.map_map] at hg
  simp only [arrayTysL, sigCtx, List.flatMap_map, List.map_append, List.map_flatMap,
    procArrayTys_sig]
  congr 2
  · congr 1
    · congr 1; funext c
      have := tysArrayTys_sig a b (c.fields.map (·.ty))
      simpa [List.map_map, Function.comp_def] using this
    · congr 1; funext c
      exact tysArrayTys_sig a b [c.base]
  · simpa [Function.comp_def] using hg

end Sig

/-- The array types of type schemes that mention no `d` mention no `d`. -/
theorem tysArrayTys_dynFree {d : String} {ts : List LTy} (h : ∀ t ∈ ts, ltyHasCon d t = false) :
    ∀ u ∈ tysArrayTys ts, u.hasCon d = false := by
  intro u hu
  simp only [tysArrayTys, List.mem_flatMap] at hu
  obtain ⟨⟨vs, m⟩, ht, hu⟩ := hu
  exact hasCon_monoArrayTys m (h _ ht) u hu

/-- The array types of a command whose types mention no `d` mention no `d`. -/
theorem cmdArrayTys_dynFree {d : String} {c : IRCmd} (h : ∀ t ∈ cmdTys c, ltyHasCon d t = false) :
    ∀ u ∈ cmdArrayTys c, u.hasCon d = false := by
  intro u hu
  cases c with
  | cmd k =>
    cases k with
    | init x ty e md =>
      obtain ⟨vs, m⟩ := ty
      exact hasCon_monoArrayTys m (h (.forAll vs m) (by simp [cmdTys])) u hu
    | _ => cases hu
  | instanceOf x o ty md =>
    obtain ⟨vs, m⟩ := ty
    exact hasCon_monoArrayTys m (h (.forAll vs m) (by simp [cmdTys])) u hu
  | newArray x ty l md | readElem x arr i ty md | writeElem arr i v ty md =>
    obtain ⟨vs, m⟩ := ty
    have hm : m.hasCon d = false := h (.forAll vs m) (by simp [cmdTys])
    simp only [cmdArrayTys, List.mem_cons] at hu
    rcases hu with rfl | hu
    · simp [arrayTy, LMonoTy.hasCon, LMonoTy.hasCon.list, hm]
    · exact hasCon_monoArrayTys m hm u hu
  | _ => cases hu

/-- The array types of a context mention no `d` when its field types, constrained bases,
globals, parameters and the types of its commands mention none. -/
theorem arrayTysL_dynFree {X : UnorderedProgram} {d : String}
    (hf : ∀ c ∈ X.composites, ∀ fd ∈ c.fields, ltyHasCon d fd.ty = false)
    (hk : ∀ k ∈ X.constrained, ltyHasCon d k.base = false)
    (hg : ∀ xt ∈ X.globals, ltyHasCon d xt.2 = false)
    (hp : ∀ p ∈ X.procedures, (∀ xt ∈ p.inputs ++ p.outputs, ltyHasCon d xt.2 = false) ∧
      ∀ bd, p.body = some bd → ∀ lb ∈ bd.cfg.blocks, ∀ c ∈ lb.2.cmds, ∀ t ∈ cmdTys c,
        ltyHasCon d t = false) :
    ∀ u ∈ arrayTysL X, u.hasCon d = false := by
  intro u hu
  simp only [arrayTysL, List.mem_append, List.mem_flatMap] at hu
  rcases hu with ((⟨c, hc, hu⟩ | ⟨k, hkm, hu⟩) | hu) | ⟨p, hpm, hu⟩
  · exact tysArrayTys_dynFree (fun t ht => by
      obtain ⟨fd, hfd, rfl⟩ := List.mem_map.1 ht; exact hf c hc fd hfd) u hu
  · exact tysArrayTys_dynFree (fun t ht => by
      simp only [List.mem_singleton] at ht; exact ht ▸ hk k hkm) u hu
  · exact tysArrayTys_dynFree (fun t ht => by
      obtain ⟨xt, hxt, rfl⟩ := List.mem_map.1 ht; exact hg xt hxt) u hu
  · obtain ⟨hpa, hpb⟩ := hp p hpm
    simp only [procArrayTys, List.mem_append] at hu
    rcases hu with (hu | hu) | hu
    · exact tysArrayTys_dynFree (fun t ht => by
        obtain ⟨xt, hxt, rfl⟩ := List.mem_map.1 ht
        exact hpa xt (List.mem_append_left _ hxt)) u hu
    · exact tysArrayTys_dynFree (fun t ht => by
        obtain ⟨xt, hxt, rfl⟩ := List.mem_map.1 ht
        exact hpa xt (List.mem_append_right _ hxt)) u hu
    · cases hb : p.body with
      | none => simp [hb] at hu
      | some bd =>
        simp only [hb, Option.map_some, Option.getD_some, bodyArrayTys, List.mem_flatMap] at hu
        obtain ⟨lb, hlb, c, hc, hu⟩ := hu
        exact cmdArrayTys_dynFree (hpb bd hb lb hlb c hc) u hu

/-- A type whose element type is `e` is the array type of `e`. -/
theorem eq_arrayTy_of_arrayElem {a e : LMonoTy} (h : arrayElem? a = some e) : a = arrayTy e := by
  unfold arrayElem? at h
  split at h
  · cases h; rfl
  · cases h

/-- An expression of the output that mentions no `$Dynamic`, renamed back, is related to it. -/
theorem ExprRel.renSig {e' : Expr} (hd : e'.hasCon dynamicTy = false) :
    ExprRel (e'.renSig boxTy dynamicTy boxOp) e' :=
  ⟨by simp only [sigExpr, Expr.renSig_self], hd⟩

/-- An optional expression of the output whose value mentions no `$Dynamic`, renamed back, is
related to it. -/
theorem optRel_renSig {o : Option Expr} (h : ∀ e ∈ o, e.hasCon dynamicTy = false) :
    Option.Rel ExprRel (o.map (·.renSig boxTy dynamicTy boxOp)) o := by
  cases o with
  | none => exact .none
  | some e => exact .some (ExprRel.renSig (h e rfl))

/-- A field declaration after a signature map from a sort to itself is itself. -/
theorem sigField_box (d : FieldDecl) : sigField boxTy boxTy d = d := by
  rcases d with ⟨n, t⟩
  simp [sigField, sigLTy_box]

namespace CtxRen

variable {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ')
include hc


omit hc in
/-- Two field declarations whose types mention no `$Dynamic` and that read back alike are
equal. -/
theorem sigField_inj {d d' : FieldDecl} (hd : ltyHasCon dynamicTy d.ty = false)
    (hd' : ltyHasCon dynamicTy d'.ty = false)
    (h : sigField boxTy dynamicTy d = sigField boxTy dynamicTy d') : d = d' := by
  rcases d with ⟨n, ⟨vs, t⟩⟩
  rcases d' with ⟨n', ⟨vs', t'⟩⟩
  simp only [sigField, sigLTy, mapLTyTys, sigTy, FieldDecl.mk.injEq, LTy.forAll.injEq] at h
  obtain ⟨rfl, rfl, ht⟩ := h
  rw [LMonoTy.renCon_inj hd hd' ht]

/-- The fields of a new object of a class in the contexts: those of the output read back as
the input's, and mention no `$Dynamic`. -/
theorem newFields_rel (ty : TypeName) :
    List.Rel₂ (fun p p' => (p'.1, sigField boxTy dynamicTy p'.2) = (p.1, sigField boxTy boxTy p.2) ∧
      ltyHasCon dynamicTy p'.2.ty = false) (newFields Γ ty) (newFields Γ' ty) := by
  have e1 := newFields_sig boxTy dynamicTy boxOp Γ' ty
  rw [hc.readBack, newFields_sig] at e1
  refine rel₂_of_map_eq e1.symm fun p hp => ?_
  obtain ⟨c, hcm, hd⟩ := mem_newFields hp
  exact hc.fieldsDyn c hcm _ hd

/-- The witnesses of the constrained types of a name in the contexts. -/
private theorem witness_eq (n : TypeName) :
    (Γ'.constrained.find? (fun k : ConstrainedDecl => k.name == n)).map (·.witness) =
      (Γ.constrained.find? (fun k : ConstrainedDecl => k.name == n)).map (·.witness) :=
  hc.shape (fun X => (X.constrained.find? (fun k : ConstrainedDecl => k.name == n)).map
    (·.witness)) fun a b on X => by
    simp only [sigCtx, List.find?_map, Option.map_map]
    rfl

/-- The witness of the constrained type a type scheme of the output names, and the input's of
the scheme read back: both none, or the same witness, related to itself, when the name of the
type scheme is stable under the renaming back (`TyStable`). -/
private theorem conWitness_rel {ty : LTy} (hst : TyStable boxTy dynamicTy Γ' ty) :
    Option.Rel (fun k k' : ConstrainedDecl => k'.witness = k.witness ∧ k' ∈ Γ'.constrained)
      ((conTyName? (sigLTy boxTy dynamicTy ty)).bind fun n =>
        Γ.constrained.find? (fun k : ConstrainedDecl => k.name == n))
      ((conTyName? ty).bind fun n => Γ'.constrained.find? (fun k : ConstrainedDecl => k.name == n)) := by
  have hw' : ∀ n, Option.Rel
      (fun k k' : ConstrainedDecl => k'.witness = k.witness ∧ k' ∈ Γ'.constrained)
      (Γ.constrained.find? (fun k : ConstrainedDecl => k.name == n))
      (Γ'.constrained.find? (fun k : ConstrainedDecl => k.name == n)) := by
    intro n
    have hw := hc.witness_eq n
    cases h' : Γ'.constrained.find? (fun k : ConstrainedDecl => k.name == n) <;>
      cases h : Γ.constrained.find? (fun k : ConstrainedDecl => k.name == n) <;>
      rw [h, h'] at hw <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
        Option.some.injEq] at hw
    · exact .none
    · exact .some ⟨hw, List.mem_of_find?_eq_some h'⟩
  have hnone : ∀ n, (∀ k ∈ Γ'.constrained, k.name ≠ n) →
      Γ'.constrained.find? (fun k : ConstrainedDecl => k.name == n) = none :=
    fun n h => List.find?_eq_none.2 fun k hk => by simpa using h k hk
  cases harr : (LTy.toMonoType? ty >>= arrayElem?) with
  | none =>
    rw [conTyName_sig _ _ ty harr]
    cases conTyName? ty with
    | none => exact .none
    | some n =>
      simp only [Option.map_some, Option.bind_some]
      by_cases hn : n = boxTy
      · subst hn
        have h1 : Γ.constrained.find? (fun k : ConstrainedDecl =>
            k.name == sigName boxTy dynamicTy boxTy) = none :=
          List.find?_eq_none.2 fun k hk => by simp [sigName, (hc.names₀.constrained k hk).2]
        rw [h1, hnone _ fun k hk => (hc.names.constrained k hk).1]
        exact .none
      · have hs : sigName boxTy dynamicTy n = n := by simp [sigName, hn]
        rw [hs]
        exact hw' n
  | some m =>
    obtain ⟨s, rfl, h1, h2⟩ := conTyName_sig_array boxTy dynamicTy harr
    rw [h1, h2]
    simp only [Option.bind_some]
    by_cases h : Cortex.mangle (sigTy boxTy dynamicTy s) = Cortex.mangle s
    · rw [h]; exact hw' _
    · have hs := hst s rfl h
      have := hw' (Cortex.mangle (sigTy boxTy dynamicTy s))
      rw [hnone _ fun k hk => (hs k hk).2] at this
      rw [hnone _ fun k hk => (hs k hk).1]
      revert this
      cases Γ.constrained.find? (fun k : ConstrainedDecl =>
          k.name == Cortex.mangle (sigTy boxTy dynamicTy s)) with
      | none => intro; exact .none
      | some _ => intro h; cases h

/-- The value of an optional witness or of a default, at related constrained types, is related. -/
private theorem elim_rel {A B : Option ConstrainedDecl} {u u' : Option Expr}
    (hw : Option.Rel (fun k k' : ConstrainedDecl => k'.witness = k.witness ∧ k' ∈ Γ'.constrained)
      A B) (hu : Option.Rel ExprRel u u') :
    Option.Rel ExprRel (A.elim u (·.witness)) (B.elim u' (·.witness)) := by
  cases hw with
  | none => exact hu
  | some h =>
    rename_i k k'
    simp only [Option.elim, ← h.1]
    cases hk : k'.witness with
    | none => exact .none
    | some e =>
      have := hc.witnesses k' h.2 e hk
      exact .some (ExprRel.of_fixed this.1 this.2)

/-- A type scheme of the output that mentions no `$Dynamic` has a stable name (`TyStable`). -/
theorem tyStable {t : LTy} (ht : ltyHasCon dynamicTy t = false) : TyStable boxTy dynamicTy Γ' t :=
  fun s hs => hc.mangle s (by subst hs; exact ht)

/-- The erased type of a field of the output that mentions no `$Dynamic`, renamed back, is the
input's. -/
theorem fieldMonoTy_sig {d' : FieldDecl} (hd : ltyHasCon dynamicTy d'.ty = false) :
    fieldMonoTy Γ (sigField boxTy dynamicTy d') = (fieldMonoTy Γ' d').renCon boxTy dynamicTy := by
  have hd' : (fieldDeclTy d').hasCon dynamicTy = false := by
    rcases d' with ⟨n, ⟨vs, t⟩⟩; exact hd
  rw [fieldMonoTy_eq, fieldMonoTy_eq, fieldDeclTy_sig, sigTy, hc.eraseMono hd']

omit hc in
/-- The initializers of related lists of initializers are related. -/
theorem lookup_rel : ∀ {inits inits' : List (FieldRef × Expr)},
    List.Rel₂ (fun p p' => p'.1 = p.1 ∧ ExprRel p.2 p'.2) inits inits' → ∀ r : FieldRef,
      Option.Rel ExprRel (inits.lookup r) (inits'.lookup r)
  | [], [], .nil, _ => .none
  | (r₁, _) :: _, (r₁', _) :: _, .cons ⟨h1, he⟩ hs, r => by
    simp only at h1
    subst h1
    simp only [List.lookup_cons]
    split
    · exact .some he
    · exact lookup_rel hs r

omit hc in
/-- Related lists of initializers list the same fields. -/
theorem lookup_isSome_eq {inits inits' : List (FieldRef × Expr)}
    (hi : List.Rel₂ (fun p p' => p'.1 = p.1 ∧ ExprRel p.2 p'.2) inits inits') (r : FieldRef) :
    (inits.lookup r).isSome = (inits'.lookup r).isSome := by
  rcases option_rel_cases (lookup_rel hi r) with ⟨h1, h2⟩ | ⟨e, e', h1, h2, -⟩ <;> simp [h1, h2]

omit hc in
/-- The filters of related lists by predicates that agree on related elements are related. -/
private theorem rel₂_filter_of {α β : Type _} {R : α → β → Prop} {P : α → Bool} {P' : β → Bool}
    (hP : ∀ a b, R a b → P a = P' b) :
    ∀ {l : List α} {l' : List β}, List.Rel₂ R l l' → List.Rel₂ R (l.filter P) (l'.filter P')
  | [], [], .nil => .nil
  | a :: _, b :: _, .cons hab hl => by
    simp only [List.filter_cons, hP a b hab]
    split
    · exact .cons hab (rel₂_filter_of hP hl)
    · exact rel₂_filter_of hP hl

/-- The fields a `new` with related initializers writes, in the contexts: those of the output
read back as the input's, and mention no `$Dynamic`. -/
theorem listedFields_rel (ty : TypeName) {inits inits' : List (FieldRef × Expr)}
    (hi : List.Rel₂ (fun p p' => p'.1 = p.1 ∧ ExprRel p.2 p'.2) inits inits') :
    List.Rel₂ (fun p p' => (p'.1, sigField boxTy dynamicTy p'.2) = (p.1, sigField boxTy boxTy p.2) ∧
      ltyHasCon dynamicTy p'.2.ty = false) (listedFields Γ ty inits) (listedFields Γ' ty inits') :=
  rel₂_filter_of (fun p p' hp => by
    rw [(Prod.mk.inj hp.1).1, lookup_isSome_eq hi]) (hc.newFields_rel ty)

/-- The array types of the output, renamed back, are those of the input. -/
theorem arrayTysL_eq : (arrayTysL Γ').map (LMonoTy.renCon boxTy dynamicTy) = arrayTysL Γ := by
  have h := arrayTysL_sig boxTy dynamicTy boxOp Γ'
  rw [hc.readBack, arrayTysL_sig] at h
  simpa [sigTy, LMonoTy.renCon_self'] using h.symm

/-- No array type of the output mentions `$Dynamic`. -/
theorem arrayTysL_dyn : ∀ u ∈ arrayTysL Γ', u.hasCon dynamicTy = false :=
  arrayTysL_dynFree hc.fieldsDyn hc.constrainedDyn hc.globalsDyn fun p hp =>
    ⟨(hc.procsDyn p hp).1, fun bd hb lb hlb c hcm => ((hc.procsDyn p hp).2.2.2 bd hb lb hlb).1 c hcm |>.2⟩

/-- **An array type of the input is one of the output**: the array type of an element type of
the output that mentions no `$Dynamic`, renamed back, is an array type of the input exactly when
it is one of the output. -/
theorem arrayTy_mem {t' : LMonoTy} (ht : t'.hasCon dynamicTy = false) :
    arrayTy (t'.renCon boxTy dynamicTy) ∈ arrayTys Γ ↔ arrayTy t' ∈ arrayTys Γ' := by
  rw [mem_arrayTys, mem_arrayTys, ← hc.arrayTysL_eq, List.mem_map]
  constructor
  · rintro ⟨u', hu', he⟩
    have hd : (arrayTy t').hasCon dynamicTy = false := by
      simp [arrayTy, LMonoTy.hasCon, LMonoTy.hasCon.list, ht]
    rw [show arrayTy (t'.renCon boxTy dynamicTy) = (arrayTy t').renCon boxTy dynamicTy by
      simp [arrayTy, LMonoTy.renCon_tcons]] at he
    exact LMonoTy.renCon_inj (hc.arrayTysL_dyn u' hu') hd he ▸ hu'
  · intro h
    exact ⟨_, h, by simp [arrayTy, LMonoTy.renCon_tcons]⟩

/-- The erased element types of the output mention no `$Dynamic` and, renamed back, are erased
element types of the input. -/
theorem elemTys_rel : ∀ t' ∈ elemTys Γ', t'.hasCon dynamicTy = false ∧
    t'.renCon boxTy dynamicTy ∈ elemTys Γ := by
  intro t' ht'
  simp only [elemTys, List.mem_eraseDups, List.mem_filterMap, Option.map_eq_some_iff] at ht' ⊢
  obtain ⟨a', ha', e', he', rfl⟩ := ht'
  have hd := hc.arrayTysL_dyn a' (mem_arrayTys.1 ha')
  obtain rfl := eq_arrayTy_of_arrayElem he'
  have hed : e'.hasCon dynamicTy = false := by
    simpa [arrayTy, LMonoTy.hasCon, LMonoTy.hasCon.list] using hd
  refine ⟨hasCon_eraseMono (by decide) hc.constrainedDyn hed, arrayTy (e'.renCon boxTy dynamicTy),
    (hc.arrayTy_mem hed).2 ha', e'.renCon boxTy dynamicTy, rfl, hc.eraseMono hed⟩

/-- The erased element types of the input are those of the output renamed back. -/
theorem elemTys_back : ∀ t ∈ elemTys Γ, ∃ t' ∈ elemTys Γ', t = t'.renCon boxTy dynamicTy := by
  intro t ht
  simp only [elemTys, List.mem_eraseDups, List.mem_filterMap, Option.map_eq_some_iff] at ht ⊢
  obtain ⟨a, ha, e, he, rfl⟩ := ht
  rw [mem_arrayTys, ← hc.arrayTysL_eq, List.mem_map] at ha
  obtain ⟨a', ha', rfl⟩ := ha
  rw [arrayElem_renCon, Option.map_eq_some_iff] at he
  obtain ⟨e', he', rfl⟩ := he
  have hd := hc.arrayTysL_dyn a' ha'
  have hed : e'.hasCon dynamicTy = false := by
    rw [eq_arrayTy_of_arrayElem he'] at hd
    simpa [arrayTy, LMonoTy.hasCon, LMonoTy.hasCon.list] using hd
  exact ⟨_, ⟨a', mem_arrayTys.2 ha', e', he', rfl⟩, hc.eraseMono hed⟩

end CtxRen

/-! ## Commands of the output that mention no `$Dynamic` -/

/-- The allocation conjunct of a constrained type whose base mentions no `$Dynamic` mentions no
`$Dynamic`. -/
theorem hasCon_compositeAllocT {B : LTy} (hb : ltyHasCon dynamicTy B = false) (e : Expr)
    (he : e.hasCon dynamicTy = false := by simp [mkFvar, Expr.hasCon, Location.hasCon]) :
    (compositeAllocT B e).hasCon dynamicTy = false := by
  obtain ⟨vs, b⟩ := B
  simp only [ltyHasCon] at hb
  simpa [compositeAllocT, apiCall, LExpr.mkApp, mkFvar, readHeapVar, Expr.hasCon, Location.hasCon,
    heapTy, LMonoTy.hasCon, LMonoTy.hasCon.list, LMonoTy.arrow, dynamicTy] using And.intro hb he

section Checks

variable {Γ : UnorderedProgram} (hcs : ∀ k ∈ Γ.constrained, k.constraint.hasCon dynamicTy = false)
  (hcb : ∀ k ∈ Γ.constrained, ltyHasCon dynamicTy k.base = false)
include hcs hcb

/-- The constraints the relation checks mention no `$Dynamic` when those of the context do not. -/
theorem semConstrained_dynFree : ∀ k ∈ semConstrained Γ, k.constraint.hasCon dynamicTy = false := by
  intro k hk
  simp only [semConstrained, List.mem_map] at hk
  obtain ⟨c, hcm, rfl⟩ := hk
  split
  · have hop : ∀ y z : Expr, andT y z = .app Core.coreLoc (.app Core.coreLoc
        (.op default ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool)))) y) z :=
      fun _ _ => rfl
    have h2 := hasCon_compositeAllocT (hcb c hcm) (mkFvar c.binder.name)
    simp only [hop, Expr.hasCon, hcs c hcm, h2, Bool.or_false]
    decide
  · exact hcs c hcm

/-- The check of a constraint on an expression that mentions no `$Dynamic` mentions none. -/
theorem checkOf_dynFree (assert : Bool) (t : String) {e : Expr} (he : e.hasCon dynamicTy = false)
    (md : MD) : ∀ k ∈ checkOf Γ assert t e md, IRDynFree (.cmd k) := by
  intro k hk
  simp only [checkOf] at hk
  split at hk
  · cases hk
  · rename_i p hp
    have := hasCon_pred (semConstrained_dynFree hcs hcb) he hp
    split at hk <;> simp_all [IRDynFree, LowerGlobals.cmdExprs, cmdTys]

/-- The assumption at a read of an expression that mentions no `$Dynamic` mentions none. -/
theorem readCheckOf_dynFree (t : String) {e : Expr} (he : e.hasCon dynamicTy = false) (md : MD) :
    ∀ k ∈ readCheckOf Γ t e md, IRDynFree (.cmd k) := by
  intro k hk
  obtain ⟨u, -, hk⟩ := mem_readCheckOf hk
  exact checkOf_dynFree hcs hcb false u he md k hk

/-- The check of a cast of an expression that mentions no `$Dynamic` mentions none. -/
theorem castCheckOf_dynFree (mode : CastMode) (t : String) {e : Expr}
    (he : e.hasCon dynamicTy = false) (md : MD) :
    ∀ k ∈ castCheckOf Γ mode t e md, IRDynFree (.cmd k) := by
  cases mode
  · exact checkOf_dynFree hcs hcb true t he md
  · exact readCheckOf_dynFree hcs hcb t he md

/-- The check of a variable mentions no `$Dynamic`. -/
theorem checkVar_dynFree (vars : List (String × String)) (assert : Bool)
    (x : Core.Expression.Ident) (md : MD) :
    ∀ k ∈ checkVar Γ vars assert x md, IRDynFree (.cmd k) := by
  intro k hk
  simp only [checkVar] at hk
  split at hk
  · exact checkOf_dynFree hcs hcb assert _ (by simp [mkFvar, Expr.hasCon, Location.hasCon]) md k hk
  · cases hk

/-- The assumption after a nondeterministic write mentions no `$Dynamic`. -/
theorem havocCheck_dynFree (vars : List (String × String)) (x : Core.Expression.Ident) (md : MD) :
    ∀ k ∈ havocCheck Γ vars x md, IRDynFree (.cmd k) := by
  intro k hk
  obtain ⟨_, u, -, -, hk⟩ := mem_havocCheck hk
  exact checkOf_dynFree hcs hcb false u (by simp [mkFvar, Expr.hasCon, Location.hasCon]) md k hk

omit hcs hcb in
/-- A guarded check mentions no `$Dynamic` when the check does not. -/
theorem guardCheck_dynFree (v : String) {k : Cmd CortexExpression} (hk : IRDynFree (.cmd k)) :
    IRDynFree (.cmd (guardCheck v k)) := by
  have hor : ∀ e : Expr, e.hasCon dynamicTy = false →
      (mkOr (mkFvar v) e).hasCon dynamicTy = false :=
    fun e he => hasCon_mkApp (by simp [boolOpTy, Expr.hasCon, LMonoTy.hasCon, LMonoTy.hasCon.list,
      LMonoTy.arrow, LMonoTy.bool, dynamicTy]) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro _ (rfl | rfl)
        · simp [mkFvar, Expr.hasCon, Location.hasCon]
        · exact he)
  rcases k with _ | _ | ⟨l, e, md⟩ | ⟨l, e, md⟩ | _ <;>
    simp_all [guardCheck, IRDynFree, LowerGlobals.cmdExprs, cmdTys]

/-- The checks before a call with arguments that mention no `$Dynamic` mention none. -/
theorem callPreChecks_dynFree (q : ProcName) {args : List Expr}
    (ha : ∀ e ∈ args, e.hasCon dynamicTy = false) (md : MD) :
    ∀ k ∈ callPreChecks Γ q args md, IRDynFree (.cmd k) := by
  intro k hk
  simp only [callPreChecks, List.mem_flatMap] at hk
  obtain ⟨⟨t?, a⟩, hm, hk⟩ := hk
  cases t? with
  | none => cases hk
  | some t => exact checkOf_dynFree hcs hcb true t (ha a (List.of_mem_zip hm).2) md k hk

/-- The checks after a call mention no `$Dynamic`. -/
theorem callPostChecks_dynFree (vars : List (String × String)) (lhs : List Core.Expression.Ident)
    (q : ProcName) (md : MD) : ∀ k ∈ callPostChecks Γ vars lhs q md, IRDynFree (.cmd k) := by
  have hpost : ∀ k ∈ ((procConstrained Γ q).2.zip lhs).flatMap (fun (t?, x) => (match t? with
      | some t => checkOf Γ false t (mkFvar x.name) md
      | none => []) ++
        if vars.lookup x.name == t? then [] else checkVar Γ vars true x md),
      IRDynFree (.cmd k) := by
    intro k hk
    simp only [List.mem_append, List.mem_flatMap] at hk
    rcases hk with ⟨⟨t?, x⟩, -, hk | hk⟩
    · cases t? with
      | none => cases hk
      | some t =>
        exact checkOf_dynFree hcs hcb false t (by simp [mkFvar, Expr.hasCon, Location.hasCon]) md
          k hk
    · split at hk
      · cases hk
      · exact checkVar_dynFree hcs hcb vars true x md k hk
  intro k hk
  simp only [callPostChecks] at hk
  split at hk
  · obtain ⟨k₀, hk₀, rfl⟩ := List.mem_map.1 hk
    exact guardCheck_dynFree _ (hpost k₀ hk₀)
  · exact hpost k hk

/-- A base command that mentions no `$Dynamic` and its checks mention none. -/
theorem checkedBaseCmd_dynFree (vars : List (String × String)) {k : Cmd CortexExpression}
    (hk : IRDynFree (.cmd k)) : ∀ k₁ ∈ checkedBaseCmd Γ vars k, IRDynFree (.cmd k₁) := by
  intro k₁ hk₁
  rcases k with ⟨x, t, e | _, md⟩ | ⟨x | _ | _, e | _, md⟩ | _ | _ | _ <;>
    simp only [checkedBaseCmd, List.mem_cons] at hk₁ <;>
    rcases hk₁ with rfl | hk₁ <;>
    first
    | exact hk
    | exact checkVar_dynFree hcs hcb vars _ _ _ _ hk₁
    | exact havocCheck_dynFree hcs hcb vars _ _ _ hk₁
    | cases hk₁

/-- **A command that mentions no `$Dynamic` and its checks mention none.** -/
theorem checkedCmd_dynFree (vars : List (String × String)) {c : IRCmd} (hc : IRDynFree c) :
    ∀ c₁ ∈ checkedCmd Γ vars c, IRDynFree c₁ := by
  intro c₁ hc₁
  have hvar : ∀ x : Core.Expression.Ident, (mkFvar x.name).hasCon dynamicTy = false :=
    fun _ => by simp [mkFvar, Expr.hasCon, Location.hasCon]
  cases c with
  | cmd k =>
    by_cases hw : ∃ o r e md, k = .set (.field o r) (.det e) md
    · obtain ⟨o, r, e, md, rfl⟩ := hw
      have he : Expr.hasCon dynamicTy e = false := hc.1 e (by simp [LowerGlobals.cmdExprs,
        LowerGlobals.eOrN])
      simp only [checkedCmd] at hc₁
      split at hc₁
      · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hc₁
        rcases hc₁ with ⟨k, hk, rfl⟩ | rfl
        · exact checkOf_dynFree hcs hcb true _ he md k hk
        · exact hc
      · simp only [List.mem_singleton] at hc₁
        exact hc₁ ▸ hc
    cases hfr : (IRCmd.cmd k).fieldRead? with
    | some q =>
      obtain ⟨x, o, r, md⟩ := q
      obtain ⟨m, ty, rfl⟩ := fieldRead?_cmd_some hfr
      simp only [checkedCmd] at hc₁
      split at hc₁
      · simp only [List.mem_cons, List.mem_map, List.mem_append] at hc₁
        rcases hc₁ with rfl | ⟨k, hk | hk, rfl⟩
        · exact hc
        · exact readCheckOf_dynFree hcs hcb _ (hvar x) md k hk
        · split at hk
          · cases hk
          · exact checkVar_dynFree hcs hcb vars true x md k hk
      · simp only [List.mem_singleton] at hc₁
        exact hc₁ ▸ hc
    | none =>
      rw [checkedCmd_base hfr fun o r e md h => hw ⟨o, r, e, md, h⟩] at hc₁
      obtain ⟨k₁, hk₁, rfl⟩ := List.mem_map.1 hc₁
      exact checkedBaseCmd_dynFree hcs hcb vars hc k₁ hk₁
  | instanceOf x o t md =>
    simp only [checkedCmd] at hc₁
    split at hc₁
    · rename_i test htest
      simp only [List.mem_cons, List.mem_map] at hc₁
      rcases hc₁ with rfl | ⟨k, hk, rfl⟩
      · obtain ⟨n, -, hp⟩ := Option.bind_eq_some_iff.1 htest
        have ho : o.hasCon dynamicTy = false := hc.1 o (by simp [LowerGlobals.cmdExprs])
        simp [IRDynFree, LowerGlobals.cmdExprs, LowerGlobals.eOrN, cmdTys, Location.exprs,
          hasCon_pred hcs ho hp]
      · exact checkVar_dynFree hcs hcb vars true x md k hk
    · simp only [List.mem_singleton] at hc₁
      exact hc₁ ▸ hc
  | call lhs q args md =>
    simp only [checkedCmd, List.mem_append, List.mem_map, List.mem_singleton] at hc₁
    rcases hc₁ with (⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩
    · exact callPreChecks_dynFree hcs hcb q (fun e he => hc.1 e he) md k hk
    · exact hc
    · exact callPostChecks_dynFree hcs hcb vars lhs q md k hk
  | virtualCall lhs o m args md =>
    simp only [checkedCmd, List.mem_cons, List.mem_map] at hc₁
    rcases hc₁ with rfl | ⟨k, hk, rfl⟩
    · exact hc
    · exact callPostChecks_dynFree hcs hcb vars lhs _ md k hk
  | cast x t e mode md =>
    simp only [checkedCmd, List.mem_cons, List.mem_map, List.mem_append] at hc₁
    rcases hc₁ with rfl | ⟨k, hk | hk, rfl⟩
    · have he : e.hasCon dynamicTy = false := hc.1 e (by simp [LowerGlobals.cmdExprs])
      simp [IRDynFree, LowerGlobals.cmdExprs, LowerGlobals.eOrN, cmdTys, Location.exprs, he]
    · exact castCheckOf_dynFree hcs hcb mode t (hvar x) md k hk
    · split at hk
      · cases hk
      · exact checkVar_dynFree hcs hcb vars true x md k hk
  | new x n inits md =>
    simp only [checkedCmd, newChecks, List.mem_append, List.mem_map, List.mem_singleton] at hc₁
    rcases hc₁ with ⟨k, hk, rfl⟩ | rfl
    · obtain ⟨⟨r, d⟩, -, hk⟩ := List.mem_flatMap.1 hk
      cases hl : inits.lookup r with
      | none => simp [hl] at hk
      | some e =>
        simp only [hl] at hk
        exact checkOf_dynFree hcs hcb true _ (hc.1 e (List.mem_map.2
          ⟨(r, e), List.mem_of_lookup_eq_some hl, rfl⟩)) md k hk
    · exact hc
  | readElem x a i t md =>
    obtain ⟨vs, m⟩ := t
    simp only [checkedCmd, List.mem_cons, List.mem_map, List.mem_append] at hc₁
    rcases hc₁ with rfl | ⟨k, hk | hk, rfl⟩
    · exact hc
    · exact readCheckOf_dynFree hcs hcb _ (hvar x) md k hk
    · split at hk
      · cases hk
      · exact checkVar_dynFree hcs hcb vars true x md k hk
  | arrayLength x a md =>
    simp only [checkedCmd, List.mem_cons, List.mem_map] at hc₁
    rcases hc₁ with rfl | ⟨k, hk, rfl⟩
    · exact hc
    · exact checkVar_dynFree hcs hcb vars true x md k hk
  | instanceOfComponent x o a md =>
    simp only [checkedCmd, List.mem_cons, List.mem_map] at hc₁
    rcases hc₁ with rfl | ⟨k, hk, rfl⟩
    · exact hc
    · exact checkVar_dynFree hcs hcb vars true x md k hk
  | _ =>
    simp only [checkedCmd, List.mem_singleton] at hc₁
    exact hc₁ ▸ hc

end Checks

/-! ## Checked commands -/

/-- A signature map from a sort to itself keeps the names of field casts. -/
theorem mangleStableAt_self (Γ : UnorderedProgram) (t : LMonoTy) :
    MangleStableAt boxTy boxTy Γ t := by
  intro h
  simp [sigTy, LMonoTy.renCon_self] at h

/-- `Bool.And`, `Bool.Or`, `Heap.allocated` and `$Ref.ofComposite` read back as themselves. -/
theorem opsKept_boxOp : OpsKept boxOp :=
  ⟨boxOp_eq_self (by decide) (by decide) (by decide), boxOp_eq_self (by decide) (by decide) (by decide),
    boxOp_eq_self (by decide) (by decide) (by decide), boxOp_eq_self (by decide) (by decide) (by decide)⟩

namespace CtxRen

variable {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ')
include hc

/-- A read assumes the same type in related contexts. -/
theorem readTy_eq : readTy Γ = readTy Γ' := by
  have e1 := readTy_sig boxOp hc.names hc.sigStable fun k hk => readsHeapE_sig
    (eraseExpr_sig boxOp hc.names hc.stateFns.1 hc.stateFns.2 hc.mangle hc.sigStable
      hc.readOps (fun _ _ h => hc.fieldDeclDyn h) (by decide)
      (renCon_eq_stampTy_iff (by decide) (by decide)) nullOpsKept_boxOp hc.constraintsDyn _
      (hc.constraintsDyn k hk))
  have e2 := readTy_sig (a := boxTy) (b := boxTy) id hc.namesId (sigStable_refl boxTy Γ) fun _ _ =>
    readsHeapE_sig (eraseExpr_self id hc.namesId (sfOpsKept_id Γ) (readOpsKept_id boxTy Γ)
      nullOpsKept_id _)
  rw [hc.readBack, e2] at e1
  exact e1

/-- **The checks the relation puts around related commands are related**, for constrained
variables of the contexts. -/
theorem checkedCmd_rel {vars : List (String × String)} (hv : VarsConstrained Γ vars)
    (hv' : VarsConstrained Γ' vars) {c c' : IRCmd} (hcc : CmdRel c c') :
    List.Rel₂ CmdRel (checkedCmd Γ vars c) (checkedCmd Γ' vars c') := by
  have e1 := checkedCmd_sig boxOp hc.names hc.sigStable opsKept_boxOp
    (fun cd hcd d hd => hc.mangle _ (by
      have := hc.fieldsDyn cd hcd d hd
      rcases d with ⟨n, ⟨vs, t⟩⟩
      exact this)) hv' c' (fun x arr i vs m md he => hc.mangle m (by
      subst he
      exact hcc.2.2 (.forAll vs m) (by simp [cmdTys])))
    (readTy_sig boxOp hc.names hc.sigStable fun k hk => readsHeapE_sig
      (eraseExpr_sig boxOp hc.names hc.stateFns.1 hc.stateFns.2 hc.mangle hc.sigStable
        hc.readOps (fun _ _ h => hc.fieldDeclDyn h) (by decide)
        (renCon_eq_stampTy_iff (by decide) (by decide)) nullOpsKept_boxOp hc.constraintsDyn _
        (hc.constraintsDyn k hk)))
  have e2 := checkedCmd_sig (a := boxTy) (b := boxTy) id hc.namesId (sigStable_refl boxTy Γ)
    ⟨rfl, rfl, rfl, rfl⟩
    (fun _ _ _ _ => mangleStableAt_self Γ _) hv c (fun _ _ _ _ _ _ _ => mangleStableAt_self Γ _)
    (readTy_sig (a := boxTy) (b := boxTy) id hc.namesId (sigStable_refl boxTy Γ) fun _ _ =>
      readsHeapE_sig (eraseExpr_self id hc.namesId (sfOpsKept_id Γ) (readOpsKept_id boxTy Γ)
        nullOpsKept_id _))
  rw [hcc.1, hc.readBack, e2] at e1
  exact rel₂_of_map_eq e1.symm fun x hx =>
    checkedCmd_dynFree hc.constraintsDyn hc.constrainedDyn vars ⟨hcc.2.1, hcc.2.2⟩ x hx

end CtxRen

/-! ## Bodies and frames -/

/-- A base command of the output that mentions no `$Dynamic` is a command that mentions none. -/
theorem irDynFree_cmd {k : Cmd CortexExpression} (h : CmdDynFree k) : IRDynFree (.cmd k) := by
  rcases k with ⟨x, t, e | _, md⟩ | ⟨l, e | _, md⟩ | _ | _ | _
  · simp_all [CmdDynFree, IRDynFree, LowerGlobals.cmdExprs, LowerGlobals.eOrN, cmdTys]
  · simp_all [CmdDynFree, IRDynFree, LowerGlobals.cmdExprs, LowerGlobals.eOrN, cmdTys]
  · refine ⟨fun y hy => ?_, by simp [cmdTys]⟩
    simp only [LowerGlobals.cmdExprs, LowerGlobals.eOrN, List.mem_append,
      List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact h.1 y hy
    · exact h.2
  · refine ⟨fun y hy => ?_, by simp [cmdTys]⟩
    simp only [LowerGlobals.cmdExprs, LowerGlobals.eOrN, List.append_nil] at hy
    exact h y hy
  all_goals simp_all [CmdDynFree, IRDynFree, LowerGlobals.cmdExprs, cmdTys]

/-- Related base commands are related commands. -/
theorem BaseRel.cmd {k k' : Cmd CortexExpression} (h : BaseRel k k') : CmdRel (.cmd k) (.cmd k') :=
  ⟨congrArg IRCmd.cmd h.1, (irDynFree_cmd h.2).1, (irDynFree_cmd h.2).2⟩

/-- The jump `tr'` of the output reads back as the input's `tr`, and its condition mentions no
`$Dynamic`. -/
@[expose] def TrRel (tr tr' : TransferCmd Label CortexExpression) : Prop :=
  tr'.mapGuard (sigExpr boxTy dynamicTy boxOp) = tr.mapGuard (sigExpr boxTy boxTy id) ∧
    ∀ e ∈ TransferCmd.guards tr', Expr.hasCon dynamicTy e = false

/-- The block `b'` of the output reads back as the input's `b`, and mentions no `$Dynamic`. -/
@[expose] def BlockRel (b b' : LBlock) : Prop :=
  List.Rel₂ CmdRel b.cmds b'.cmds ∧ TrRel b.transfer b'.transfer

/-- The body `b'` of the output reads back as the input's `b`, and mentions no `$Dynamic`. -/
@[expose] def BodyRel (b b' : Body) : Prop :=
  sigBody boxTy dynamicTy boxOp b' = sigBody boxTy boxTy id b ∧ BodyDynFree b'

/-- `lookup` in a list whose values are mapped. -/
theorem lookup_map_snd {α β γ : Type _} [BEq α] (F : β → γ) (t : α) :
    ∀ l : List (α × β), (l.map fun p => (p.1, F p.2)).lookup t = (l.lookup t).map F
  | [] => rfl
  | (k, v) :: l => by
    simp only [List.map_cons, List.lookup_cons]
    split <;> simp [lookup_map_snd F t l]

namespace BodyRel

variable {b b' : Body} (h : BodyRel b b')
include h

/-- Related bodies have the same entry. -/
theorem entry : b'.cfg.entry = b.cfg.entry := by
  have := congrArg (·.cfg.entry) h.1
  simpa [sigBody, mapBody] using this

/-- Related bodies have the same handlers. -/
theorem handlers : b'.handlers = b.handlers := by
  have := congrArg (·.handlers) h.1
  simpa [sigBody, mapBody] using this

/-- A block of the input's body has a related block of the output's at its label. -/
theorem lookup {t : Label} {blk : LBlock} (hb : b.cfg.blocks.lookup t = some blk) :
    ∃ blk', b'.cfg.blocks.lookup t = some blk' ∧ BlockRel blk blk' := by
  have hm := congrArg (fun x : Body => x.cfg.blocks.lookup t) h.1
  simp only [sigBody, mapBody] at hm
  have e1 := lookup_map_snd (mapBlock (fun c => [sigIRCmd boxTy dynamicTy boxOp c])
    (sigExpr boxTy dynamicTy boxOp)) t b'.cfg.blocks
  have e2 := lookup_map_snd (mapBlock (fun c => [sigIRCmd boxTy boxTy id c])
    (sigExpr boxTy boxTy id)) t b.cfg.blocks
  rw [e1, e2, hb] at hm
  cases hb' : b'.cfg.blocks.lookup t with
  | none => rw [hb'] at hm; cases hm
  | some blk' =>
    rw [hb'] at hm
    have hblk := Option.some.inj hm
    have hmem : (t, blk') ∈ b'.cfg.blocks := by
      obtain ⟨l₁, l₂, hl, -⟩ := List.lookup_eq_some_iff.1 hb'
      rw [hl]
      simp
    obtain ⟨hcs, htr⟩ := h.2 _ hmem
    refine ⟨blk', rfl, ?_, ?_, htr⟩
    · have hc := congrArg (fun x : LBlock => x.cmds) hblk
      simp only [mapBlock, flatMap_singleton_map] at hc
      exact rel₂_of_map_eq hc hcs
    · exact congrArg (fun x : LBlock => x.transfer) hblk

end BodyRel

/-- Pointwise related lists append to pointwise related lists. -/
theorem rel₂_append {α β : Type _} {R : α → β → Prop} {a b : List α} {a' b' : List β}
    (h : List.Rel₂ R a a') (h' : List.Rel₂ R b b') : List.Rel₂ R (a ++ b) (a' ++ b') := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h ih

/-- Pointwise related lists flat-map to pointwise related lists. -/
theorem rel₂_flatMap {α β γ δ : Type _} {R : α → β → Prop} {S : γ → δ → Prop}
    {F : α → List γ} {G : β → List δ} (hFG : ∀ a b, R a b → List.Rel₂ S (F a) (G b)) :
    ∀ {l : List α} {l' : List β}, List.Rel₂ R l l' → List.Rel₂ S (l.flatMap F) (l'.flatMap G)
  | _, _, .nil => .nil
  | _, _, .cons h hl => rel₂_append (hFG _ _ h) (rel₂_flatMap hFG hl)

/-- Pointwise related lists map to pointwise related lists. -/
theorem rel₂_map {α β γ δ : Type _} {R : α → β → Prop} {S : γ → δ → Prop} {F : α → γ}
    {G : β → δ} (hFG : ∀ a b, R a b → S (F a) (G b)) :
    ∀ {l : List α} {l' : List β}, List.Rel₂ R l l' → List.Rel₂ S (l.map F) (l'.map G)
  | _, _, .nil => .nil
  | _, _, .cons h hl => .cons (hFG _ _ h) (rel₂_map hFG hl)

/-- The postcondition `p'` of the output is the input's `p` with its condition read back. -/
@[expose] def PostRel (p p' : Postcondition) : Prop :=
  p'.label = p.label ∧ p'.md = p.md ∧ p'.free = p.free ∧ ExprRel p.cond p'.cond

/-- The output's running procedure `fr'` is the input's `fr`: related bodies and exit checks,
and the same `throws` and constrained variables, which are constrained types of both
contexts. -/
structure FrRel (Γ Γ' : UnorderedProgram) (fr fr' : Fr) : Prop where
  /-- The bodies are related. -/
  body : BodyRel fr.body fr'.body
  /-- The `throws` clauses are the same. -/
  throws : fr'.throws = fr.throws
  /-- The constrained variables are the same. -/
  vars : fr'.vars = fr.vars
  /-- The constrained variables have constrained types of the input. -/
  varsC : VarsConstrained Γ fr.vars
  /-- The constrained variables have constrained types of the output. -/
  varsC' : VarsConstrained Γ' fr.vars
  /-- The exit checks are related. -/
  exits : List.Rel₂ BaseRel fr.exits fr'.exits

/-- **The commands the relation runs for related blocks of related frames are related.** -/
theorem CtxRen.blockCmds_rel {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ')
    {fr fr' : Fr} (hfr : FrRel Γ Γ' fr fr') {b b' : LBlock} (hb : BlockRel b b') :
    List.Rel₂ CmdRel (Fr.blockCmds Γ fr b) (Fr.blockCmds Γ' fr' b') := by
  simp only [Fr.blockCmds, hfr.vars]
  refine rel₂_append (rel₂_flatMap (fun c c' h => hc.checkedCmd_rel hfr.varsC hfr.varsC' h)
    hb.1) ?_
  obtain ⟨htr, -⟩ := hb.2
  generalize b.transfer = tr at htr ⊢
  generalize b'.transfer = tr' at htr ⊢
  cases tr <;> cases tr' <;> simp at htr <;>
    first | exact .nil | exact rel₂_map (fun _ _ h => h.cmd) hfr.exits

/-! ## Events of checks and contracts -/

/-- **Related base commands emit related events**, in related factories and stores. -/
theorem emittedEvents_ren {k k' : Cmd Core.Expression} (hk : CBaseRel k k')
    (hf : FacRen boxTy dynamicTy boxOp f f') (hσ : StoreRen boxTy dynamicTy f σ σ') :
    List.Rel₂ DynEv (Cmd.emittedEvents (P := Core.Expression) k f σ)
      (Cmd.emittedEvents (P := Core.Expression) k' f' σ') := by
  obtain ⟨hk, hd⟩ := hk
  rcases k with ⟨x, t, e | _, md⟩ | ⟨x, e | _, md⟩ | ⟨(_ | _ | _ | _), l, e, md⟩ <;>
  rcases k' with ⟨x', t', e' | _, md'⟩ | ⟨x', e' | _, md'⟩ | ⟨(_ | _ | _ | _), l', e', md'⟩ <;>
  simp only [sigCCmd, reduceCtorEq, Cmd.event.injEq, true_and,
    false_and] at hk <;>
  simp only [Cmd.emittedEvents] <;>
  first
  | exact .nil
  | (obtain ⟨rfl, he, rfl⟩ := hk
     exact .cons ⟨hf, rfl, rfl, (show CExprRel e e' from ⟨he, hd⟩).eval hf hσ⟩ .nil)
  | (obtain ⟨rfl, he, rfl⟩ := hk
     have hev := (show CExprRel e e' from ⟨he, hd⟩).eval hf hσ
     exact .cons ⟨hf, rfl, rfl, hev⟩ (.cons ⟨hf, rfl, rfl, hev⟩ .nil))

/-- **Related checks emit related events**, in related factories and stores. -/
theorem CtxRen.checkEvents_ren {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ')
    {cs cs' : List (Cmd CortexExpression)} (h : List.Rel₂ BaseRel cs cs')
    (hf : FacRen boxTy dynamicTy boxOp f f') (hσ : StoreRen boxTy dynamicTy f σ σ') :
    EvRel (checkEvents Γ cs f σ) (checkEvents Γ' cs' f' σ') :=
  rel₂_flatMap (fun _ _ hk => emittedEvents_ren (hc.eraseBase hk) hf hσ) h

/-- **Related checks emit related events in the stores they read**, in related states. -/
theorem CtxRen.stateCheckEvents_ren {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ')
    {cs cs' : List (Cmd CortexExpression)} (h : List.Rel₂ BaseRel cs cs') {s s' : CState}
    (hs : StRel s s') : EvRel (stateCheckEvents Γ cs s) (stateCheckEvents Γ' cs' s') :=
  rel₂_flatMap (fun k _ hk => by
    rw [readsHeap_rel (hc.eraseBase hk)]
    split
    · exact hc.checkEvents_ren (.cons hk .nil) hs.fac
        (hs.checkStore (storeRen_heapStore hs.store hs.heap))
    · exact hc.checkEvents_ren (.cons hk .nil) hs.fac hs.store) h

/-- A base command that mentions no `$Dynamic` as a command mentions none as a base command. -/
theorem cmdDynFree_of {k : Cmd CortexExpression} (h : IRDynFree (.cmd k)) : CmdDynFree k := by
  rcases k with ⟨x, t, e | _, md⟩ | ⟨l, e | _, md⟩ | _ | _ | _
  · simp_all [CmdDynFree, IRDynFree, LowerGlobals.cmdExprs, LowerGlobals.eOrN, cmdTys]
  · simp_all [CmdDynFree, IRDynFree, LowerGlobals.cmdExprs, LowerGlobals.eOrN, cmdTys]
  · exact ⟨fun x hx => h.1 x (by simp [LowerGlobals.cmdExprs, hx]),
      h.1 e (by simp [LowerGlobals.cmdExprs, LowerGlobals.eOrN])⟩
  · exact fun x hx => h.1 x (by simp [LowerGlobals.cmdExprs, hx])
  all_goals simp_all [CmdDynFree, IRDynFree, LowerGlobals.cmdExprs, cmdTys]


/-! ## Object commands -/

/-- An integer is related to the same integer of the pulled-back interpretation. -/
theorem valRen_ofInt {tc : TyConstrInterp} (i : Int) :
    ValRen boxTy dynamicTy tc (SemValue.ofInt tc i)
      (SemValue.ofInt (pullTc boxTy dynamicTy tc) i) :=
  ⟨rfl, rfl, rfl, by simp [SemValue.ofInt, LSort.renCon, LSort.renCon.map, boxTy], .rfl⟩

/-- Related Core terms hold together, under related factories and bindings. -/
theorem CExprRel.apiHolds {e e' : CExpr} (he : CExprRel e e') {f f' : Fac}
    (hf : FacRen boxTy dynamicTy boxOp f f') {bs bs' : List (String × SemValue)}
    (hbs : BindsRen boxTy dynamicTy f bs bs') : apiHolds f bs e ↔ apiHolds f' bs' e' := by
  show _ = some (SemValue.ofBool _ true) ↔ _ = some (SemValue.ofBool _ true)
  rw [hf.model.tc]
  exact rel_ofBool_iff box_reserved.1 box_reserved.2 (he.eval hf hbs.store) true

/-- Core's conjunction is the operator `Bool.And` at `bool → bool → bool`. -/
private theorem boolAnd_opExpr : (boolAndFunc (T := Core.CoreLParams)).opExpr =
    .op default ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))) := rfl

/-- Core's conjunction over any location type is the operator `Bool.And` at
`bool → bool → bool`. -/
private theorem boolAnd_opExprL {L : Type} :
    (boolAndFunc (T := Core.CoreLParams)).opExprL (L := L) =
      .op default ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))) := rfl

/-- The renaming keeps the read of the length of an array. -/
theorem renSig_lengthReadT : lengthReadT.renSig boxTy dynamicTy boxOp = lengthReadT := by
  simp [lengthReadT, renSig_lengthT, renSig_apiVar]

/-- The renaming of a read of an element is the read at the renamed element type. -/
theorem renSig_elemReadT (t : LMonoTy) :
    (elemReadT t).renSig boxTy dynamicTy boxOp = elemReadT (t.renCon boxTy dynamicTy) := by
  simp [elemReadT, elemAtT, renSig_selectT, renSig_readT, renSig_elemsField, renSig_apiVar,
    renCon_elemMapTy]

/-- The renaming of a write of an element is the write at the renamed element type. -/
theorem renSig_elemWriteT (t : LMonoTy) :
    (elemWriteT t).renSig boxTy dynamicTy boxOp = elemWriteT (t.renCon boxTy dynamicTy) := by
  simp [elemWriteT, elemPutT, renSig_writeT, renSig_updateT, renSig_readT, renSig_elemsField,
    renSig_apiVar, renCon_elemMapTy]

/-- A write of an element of a type that mentions no `$Dynamic` mentions no `$Dynamic`. -/
theorem hasCon_elemWriteT {t : LMonoTy} (ht : t.hasCon dynamicTy = false) :
    (elemWriteT t).hasCon dynamicTy = false := by
  simp [LExpr.hasCon, elemWriteT, elemPutT, writeT, readT, updateT, elemsField, elemMapTy, apiCall,
    LExpr.mkApp, apiVar, fieldTy, heapTy, compositeTy, LMonoTy.hasCon, LMonoTy.hasCon.list,
    LMonoTy.arrow]
  simpa [dynamicTy] using ht

/-- The renaming of the check of the bounds of an index of an array is the check over the renamed
array and index. -/
theorem renSig_inBoundsT (a i : Expr) : Expr.renSig boxTy dynamicTy boxOp (inBoundsT a i) =
    inBoundsT (Expr.renSig boxTy dynamicTy boxOp a) (Expr.renSig boxTy dynamicTy boxOp i) := by
  simp (disch := decide) [inBoundsT, andT, intLeT, intLtT, intLitT, apiCall, LExpr.mkApp,
    Expr.renSig, lengthT, lengthName, renCon_intTy, renCon_boolTy, renCon_compositeTy,
    LMonoTy.renCon_arrow, boxOp_eq_self, LConst.renCon, boolAnd_opExprL]

/-- The checks of the bounds of related indices of related arrays are related. -/
theorem inBoundsT_rel {a a' i i' : Expr} (ha : ExprRel a a') (hi : ExprRel i i') :
    ExprRel (inBoundsT a i) (inBoundsT a' i') := by
  refine ⟨?_, ?_⟩
  · have h1 := ha.1
    have h2 := hi.1
    simp only [sigExpr, Expr.renSig_self] at h1 h2 ⊢
    rw [renSig_inBoundsT]
    simp [inBoundsT, andT, intLeT, intLtT, intLitT, lengthT, apiCall, LExpr.mkApp,
      boolAnd_opExprL, Expr.coreMd, h1, h2]
  · simpa [inBoundsT, andT, intLeT, intLtT, intLitT, apiCall, LExpr.mkApp, lengthT, lengthName,
      compositeTy, Expr.hasCon, LMonoTy.hasCon, LMonoTy.hasCon.list, LMonoTy.arrow, LConst.hasCon,
      dynamicTy, boolAnd_opExprL] using And.intro hi.2 ha.2

/-- The renaming keeps the check that a length is not negative. -/
theorem renSig_nonNegT : Expr.renSig boxTy dynamicTy boxOp nonNegT = nonNegT := by
  simp (disch := decide) [nonNegT, intLeT, intLitT, apiCall, mkFvar, LExpr.mkApp, Expr.renSig,
    Location.renSig, renCon_intTy, renCon_boolTy, LMonoTy.renCon_arrow, boxOp_eq_self,
    LConst.renCon]

namespace CtxRen

variable {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ')
include hc

/-- The events of the checks of the bounds of related indices of related arrays, in related
stores and heaps, are related. -/
theorem boundsEvents_ren {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f') {σ σ' : Store}
    (hσ : StoreRen boxTy dynamicTy f σ σ') {h h' : SemValue}
    (hh : ValRen boxTy dynamicTy f.model.tcInterp h h') {a a' i i' : Expr} (ha : ExprRel a a')
    (hi : ExprRel i i') (md : MD) :
    EvRel (boundsEvents Γ f σ h a i md) (boundsEvents Γ' f' σ' h' a' i' md) :=
  .cons ⟨hf, rfl, rfl, CExprRel.eval (hc.eraseRel (inBoundsT_rel ha hi)) hf
    (storeRen_heapStore hσ hh)⟩ .nil

/-- The events of the checks of related lengths are related. -/
theorem negLenEvents_ren {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f') {n n' : SemValue}
    (hn : ValRen boxTy dynamicTy f.model.tcInterp n n') (md : MD) :
    EvRel (negLenEvents Γ f n md) (negLenEvents Γ' f' n' md) :=
  .cons ⟨hf, rfl, rfl, CExprRel.eval (hc.eraseRel (ExprRel.of_fixed renSig_nonNegT
    (by simp [nonNegT, intLeT, intLitT, apiCall, LExpr.mkApp, mkFvar, Expr.hasCon,
      Location.hasCon, LMonoTy.hasCon, LMonoTy.hasCon.list, LMonoTy.arrow, LConst.hasCon,
      dynamicTy]))) hf
    (BindsRen.store (.one lenVar hn))⟩ .nil

/-- **The writes of a `new` of the input are simulated by the output's**, for related fields,
initializers, stores, heaps and objects. -/
theorem newWrites_ren {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f') {σ σ' : Store}
    (hσ : StoreRen boxTy dynamicTy f σ σ') {h h₀ o o₀ : SemValue}
    (hh : ValRen boxTy dynamicTy f.model.tcInterp h h₀)
    (ho : ValRen boxTy dynamicTy f.model.tcInterp o o₀) {inits inits' : List (FieldRef × Expr)}
    (hi : List.Rel₂ (fun p p' => p'.1 = p.1 ∧ ExprRel p.2 p'.2) inits inits') :
    ∀ {fs fs' : List (FieldRef × FieldDecl)},
      List.Rel₂ (fun p p' => (p'.1, sigField boxTy dynamicTy p'.2) = (p.1, sigField boxTy boxTy p.2) ∧
        ltyHasCon dynamicTy p'.2.ty = false) fs fs' →
      ∀ {h₁ h₁' h' : SemValue}, ValRen boxTy dynamicTy f.model.tcInterp h₁ h₁' →
        NewWrites Γ f σ h o inits fs h₁ h' →
        ∃ h'', NewWrites Γ' f' σ' h₀ o₀ inits' fs' h₁' h'' ∧
          ValRen boxTy dynamicTy f.model.tcInterp h' h''
  | [], [], .nil, _, h₁', _, hh₁, hw => by
    simp only [NewWrites] at hw
    subst hw
    exact ⟨h₁', rfl, hh₁⟩
  | (r, d) :: _, (r', d') :: _, .cons ⟨he, hd⟩ hrest, _, _, _, hh₁, hw => by
    simp only [Prod.mk.injEq, sigField_box] at he
    obtain ⟨hr, hdd'⟩ := he
    subst hr hdd'
    simp only [NewWrites] at hw ⊢
    obtain ⟨e, w, h₂, hf1, hf2, hf3, hf4, hf5, hf6, hf7⟩ := hw
    obtain ⟨d'', hd'', hty, hnd, hnm⟩ := hc.findField hf1
    have hdd : d'' = d' := by
      have hm := hc.findField_map r'
      rw [hd'', hf1] at hm
      simp only [Option.map_some, Option.some.injEq, sigField_box] at hm
      obtain ⟨c', hc', -, hdm, -⟩ := mem_of_findField hd''
      exact sigField_inj (hc.fieldsDyn c' hc' d'' hdm) hd hm
    subst hdd
    rcases option_rel_cases (lookup_rel hi r') with ⟨h8, -⟩ | ⟨e₁, e', h8, h9, hee⟩
    · rw [h8] at hf2; cases hf2
    rw [h8] at hf2; cases hf2
    rcases option_rel_cases (hc.ceval hf hσ hee) with ⟨h10, -⟩ | ⟨w₁, w', h10, h11, hw'⟩
    · rw [h10] at hf3; cases hf3
    rw [h10] at hf3; cases hf3
    have hwc : (writeT (fieldMonoTy Γ' d'') (apiVar "$h") (apiVar "$o")
        (fieldConst r' (fieldMonoTy Γ' d'')) (apiVar "$w")).hasCon dynamicTy = false := by
      simp [LExpr.hasCon, writeT, apiCall, LExpr.mkApp, apiVar, fieldConst, fieldTy, heapTy,
        compositeTy, LMonoTy.hasCon, LMonoTy.hasCon.list, LMonoTy.arrow]
      simpa [dynamicTy] using hnd
    have hrel := apiEval_ren box_reserved hf (.three "$h" "$o" "$w" hh₁ ho hw') hwc
    simp only [renSig_writeT, renSig_apiVar, renSig_fieldConst _ hnm, ← hty, hf6] at hrel
    rcases option_rel_cases hrel with ⟨h12, -⟩ | ⟨h₂₁, h₂', h12, h13, hh₂⟩
    · cases h12
    cases h12
    obtain ⟨h'', hw'', hh''⟩ := newWrites_ren hf hσ hh ho hi hrest hh₂ hf7
    exact ⟨h'', ⟨e', w', h₂', hd'', h9, h11, (safeRef_ren hf hh hw').1 hf4,
      (isOfTy_ren hf hw' hnd).1 (hty ▸ hf5), h13, hw''⟩, hh''⟩

/-- The constraint of an element type of the input holds of a value exactly when the constraint
of the related element type of the output holds of a related value. -/
theorem elemConstraint_ren {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f') {t' : LMonoTy}
    (ht : t'.hasCon dynamicTy = false)
    {w w' : SemValue} (hw : ValRen boxTy dynamicTy f.model.tcInterp w w')
    (h : ElemConstraint Γ f (t'.renCon boxTy dynamicTy) w) : ElemConstraint Γ' f' t' w' := by
  intro n p' hn hp'
  have hn₀ : constrainedName? Γ (.forAll [] (t'.renCon boxTy dynamicTy)) = some n := by
    have e1 := constrainedName_sig boxOp hc.names (hc.tyStable (t := .forAll [] t') ht)
    rw [hc.readBack] at e1
    have e2 := constrainedName_sig id hc.namesId
      (tyStable_refl boxTy Γ (.forAll [] (t'.renCon boxTy dynamicTy)))
    rw [sigLTy_box] at e2
    rw [← e2]
    exact e1.trans hn
  have e1 := pred_sig boxOp hc.names hc.sigStable opsKept_boxOp.1 n (mkFvar "$w") false
  have e2 := pred_sig id hc.namesId (sigStable_refl boxTy Γ) rfl n (mkFvar "$w") false
  rw [sigExpr_mkFvar] at e1 e2
  rw [hc.readBack, e2, hp'] at e1
  cases hp : pred Γ.constrained n (mkFvar "$w") false with
  | none => rw [hp] at e1; cases e1
  | some p =>
    simp only [hp, Option.map_some] at e1
    have he : ExprRel p p' := ⟨(Option.some.inj e1).symm,
      hasCon_pred hc.constraintsDyn (by simp [mkFvar, Expr.hasCon, Location.hasCon]) hp'⟩
    exact ((hc.eraseRel he).apiHolds hf (.one "$w" hw)).1 (h n p hn₀ hp)

/-- The checked constraint of a type of the input holds of a value exactly when that of the
related type of the output holds of a related value. -/
theorem checkedConstraint_ren {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f')
    {t' : LMonoTy} (ht : t'.hasCon dynamicTy = false) {w w' : SemValue}
    (hw : ValRen boxTy dynamicTy f.model.tcInterp w w')
    (h : CheckedConstraint Γ f (t'.renCon boxTy dynamicTy) w) : CheckedConstraint Γ' f' t' w' := by
  intro u p' hu hp' hfree'
  by_cases heq : Cortex.mangle (sigTy boxTy dynamicTy t') = Cortex.mangle t'
  · have e1 := pred_sig boxOp hc.names hc.sigStable opsKept_boxOp.1 u (mkFvar "$w") true
    have e2 := pred_sig id hc.namesId (sigStable_refl boxTy Γ) rfl u (mkFvar "$w") true
    rw [sigExpr_mkFvar] at e1 e2
    rw [hc.readBack, e2, hp'] at e1
    cases hp : pred Γ.constrained u (mkFvar "$w") true with
    | none => rw [hp] at e1; cases e1
    | some p =>
      simp only [hp, Option.map_some] at e1
      have he : ExprRel p p' := ⟨(Option.some.inj e1).symm,
        hasCon_pred hc.constraintsDyn (by simp [mkFvar, Expr.hasCon, Location.hasCon]) hp'⟩
      have hfree : ∀ ty, (heapIdent, ty) ∉ (Sem.eraseExpr Γ p).freeVars := by
        intro ty hmem
        have h1 := congrArg LExpr.freeVars (hc.eraseExpr he)
        rw [freeVars_sigCExpr, freeVars_sigCExpr] at h1
        have hm : (heapIdent, ty.map (LMonoTy.renCon boxTy boxTy)) ∈
            (Sem.eraseExpr Γ p).freeVars.map fun q => (q.1, q.2.map (LMonoTy.renCon boxTy boxTy)) :=
          List.mem_map_of_mem (f := fun q => (q.1, q.2.map (LMonoTy.renCon boxTy boxTy))) hmem
        rw [← h1] at hm
        obtain ⟨⟨y, t⟩, hy, hyq⟩ := List.mem_map.1 hm
        simp only [Prod.mk.injEq] at hyq
        exact hfree' t (hyq.1 ▸ hy)
      exact ((hc.eraseRel he).apiHolds hf (.one "$w" hw)).1 (h u p (by
        rw [show Cortex.mangle (t'.renCon boxTy dynamicTy) = Cortex.mangle t' from heq,
          hc.readTy_eq]
        exact hu) hp hfree)
  · rw [readTy_none (fun k hk => (hc.mangle t' ht heq k hk).1)] at hu
    cases hu

/-- The fields of an object of the input meet their checked constraints exactly when those of
the related object of the output, in the related heap, do. -/
theorem objConstrained_ren {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f')
    {h h' v v' : SemValue} (hh : ValRen boxTy dynamicTy f.model.tcInterp h h')
    (hv : ValRen boxTy dynamicTy f.model.tcInterp v v') (ho : ObjConstrained Γ f h v) :
    ObjConstrained Γ' f' h' v' := by
  intro c' hc' htag' r d' hd' hsub w' hw'
  obtain ⟨c, hcm, hcn⟩ := List.mem_map.1 (hc.compNames ▸ List.mem_map.2 ⟨c', hc', rfl⟩ :
    c'.name ∈ Γ.composites.map (·.name))
  rw [← hcn] at htag' hsub
  obtain ⟨d, hd, hty, hnd, hnm⟩ := hc.findField' hd'
  obtain ⟨hdt, hdn⟩ := hc.findField_declTy hd hd'
  have htag :
      apiHolds f [("$o", v)] (.eq Core.coreLoc (tagOfT (apiVar "$o")) (tagConst c.name)) := by
    simpa only [renSig_eq, renSig_apiVar, renSig_tagOfT, renSig_tagConst (hc.boxNames c hcm).1]
      using (apiHolds_ren box_reserved hf (.one "$o" hv) (hasCon_tagEq c.name)).2 htag'
  have hrel := apiEval_ren box_reserved hf (.two "$h" "$o" hh hv) (hasCon_readT hnd r)
  rw [hw'] at hrel
  simp only [renSig_readT, renSig_apiVar, renSig_fieldConst _ hnm, ← hty] at hrel
  rcases option_rel_cases hrel with ⟨-, h2⟩ | ⟨w, w₁, h1, h2, hw⟩
  · cases h2
  cases h2
  exact hc.checkedConstraint_ren hf hdn hw (hdt ▸ ho c hcm htag r d hd
    ((hc.isSubtypeTy_tcon c.name _).symm.trans hsub) w h1)

/-- The fields of the objects allocated in a heap of the input meet their checked constraints
exactly when those of the related heap of the output do. -/
theorem heapConstrained_ren {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f')
    {h h' : SemValue} (hh : ValRen boxTy dynamicTy f.model.tcInterp h h')
    (hk : HeapConstrained Γ f h) : HeapConstrained Γ' f' h' := by
  intro o' ho' ha'
  obtain ⟨o, ho, ho₀⟩ := isOfTy_exists_left hf (t := compositeTy) (by decide) ho'
  rw [renCon_compositeTy] at ho₀
  have ha := (apiHolds_ren box_reserved hf (.two "$h" "$o" hh ho)
    (e := allocatedT (apiVar "$h") (apiVar "$o")) (by decide)).2 ha'
  simp only [renSig_allocatedT, renSig_apiVar] at ha
  exact hc.objConstrained_ren hf hh ho (hk o ho₀ ha)

omit hc in
/-- A heap related to one that allocates finitely many objects allocates finitely many
objects. -/
theorem finiteAlloc_ren {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f')
    {h h' : SemValue} (hh : ValRen boxTy dynamicTy f.model.tcInterp h h')
    (hk : FiniteAlloc f h) : FiniteAlloc f' h' := by
  classical
  obtain ⟨os, hos⟩ := hk
  refine ⟨os.filterMap fun o =>
    if hr : ∃ o', ValRen boxTy dynamicTy f.model.tcInterp o o' then some hr.choose else none, ?_⟩
  intro o' ho' ha'
  obtain ⟨o, ho, ho₀⟩ := isOfTy_exists_left hf (t := compositeTy) (by decide) ho'
  rw [renCon_compositeTy] at ho₀
  have ha := (apiHolds_ren box_reserved hf (.two "$h" "$o" hh ho)
    (e := allocatedT (apiVar "$h") (apiVar "$o")) (by decide)).2 ha'
  simp only [renSig_allocatedT, renSig_apiVar] at ha
  have hex : ∃ o', ValRen boxTy dynamicTy f.model.tcInterp o o' := ⟨o', ho⟩
  refine List.mem_filterMap.2 ⟨o, hos o ho₀ ha, ?_⟩
  simp only [hex, dite_true, Option.some.injEq]
  exact (valRen_inj hex.choose_spec ho).1 rfl

/-- An inhabited element type of the input is related to an inhabited one of the output. -/
theorem elemInhabited_ren {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f') {t' : LMonoTy}
    (ht : t'.hasCon dynamicTy = false) (h : ElemInhabited Γ f (t'.renCon boxTy dynamicTy)) :
    ElemInhabited Γ' f' t' := by
  obtain ⟨w, hw, hcw⟩ := h
  rw [hc.eraseMono ht] at hw
  obtain ⟨w', hww, hw'⟩ :=
    isOfTy_exists_right hf (hasCon_eraseMono (by decide) hc.constrainedDyn ht) hw
  exact ⟨w', hw', hc.elemConstraint_ren hf ht hww hcw⟩

end CtxRen

namespace CtxRen

variable {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ') {s s' : CState} (hs : StRel s s')
include hc hs

/-- A value an expression of the input evaluates to has a related value of the related
expression of the output. -/
theorem ceval_some {e e' : Expr} (he : ExprRel e e') {v : SemValue}
    (h : Sem.ceval Γ s.env.factory s.env.store e = some v) :
    ∃ v', Sem.ceval Γ' s'.env.factory s'.env.store e' = some v' ∧
      ValRen boxTy dynamicTy s.env.factory.model.tcInterp v v' := by
  rcases option_rel_cases (hc.ceval hs.fac hs.store he) with ⟨h1, -⟩ | ⟨v₁, v', h1, h2, hv⟩
  · rw [h] at h1; cases h1
  · rw [h] at h1; cases h1; exact ⟨v', h2, hv⟩

/-- The type of a value of the input is that of a related value of the output, with `$Box` and
`$Dynamic` exchanged. -/
theorem semDynTy {v v' : SemValue} (hv : ValRen boxTy dynamicTy s.env.factory.model.tcInterp v v') :
    Sem.semDynTy Γ s.env.factory v = (Sem.semDynTy Γ' s'.env.factory v').map boxSwapTy :=
  semDynTy_ren hs.fac hs.tags hc.compNames hc.names₀.composites (fun c h => (hc.boxNames c h).1) hv

omit hc in
/-- A value of the input is a null nullable reference exactly when a related value of the output
is. -/
theorem isNullV {v v' : SemValue} (hv : ValRen boxTy dynamicTy s.env.factory.model.tcInterp v v') :
    IsNullV s.env.factory v ↔ IsNullV s'.env.factory v' := by
  refine exists_congr fun t => and_congr_right fun hn => ?_
  obtain ⟨h1, h2⟩ : (isNullT t (apiVar "$o")).hasCon dynamicTy = false ∧
      t.renCon boxTy dynamicTy = t := by
    rcases isNullableTy_cases hn with rfl | rfl <;> decide
  have h := apiHolds_ren box_reserved hs.fac (.one "$o" hv) h1
  simpa only [renSig_isNullT, renSig_apiVar, h2] using h

/-- **Allocation of an array under related states**: an allocation of the input has one of the
output of a related value and a related heap, at the related element type and length. -/
theorem newArr_ren {t' : LMonoTy} (ht : t'.hasCon dynamicTy = false) {n n' : SemValue}
    (hn : ValRen boxTy dynamicTy s.env.factory.model.tcInterp n n') {v h' : SemValue}
    (h : NewArr Γ s.env.factory s.heap (t'.renCon boxTy dynamicTy) n v h') :
    ∃ v₀ h₀', NewArr Γ' s'.env.factory s'.heap t' n' v₀ h₀' ∧
      ValRen boxTy dynamicTy s.env.factory.model.tcInterp v v₀ ∧
      ValRen boxTy dynamicTy s.env.factory.model.tcInterp h' h₀' := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := h
  have hf := hs.fac
  have hh := hs.heap
  have hab := box_reserved
  obtain ⟨ht₁, ht₂⟩ := allocated_typed n2
  obtain ⟨h₀', hh', -⟩ := isOfTy_exists_right hf (t := heapTy) (by decide) (renCon_heapTy ▸ ht₁)
  obtain ⟨v₀, hv, -⟩ := isOfTy_exists_right hf (t := compositeTy) (by decide)
    (renCon_compositeTy ▸ ht₂)
  refine ⟨v₀, h₀', ⟨?_, ?_, ?_, fun o' ho' ha' => ?_, ?_, ?_, ?_, ?_⟩, hv, hh'⟩
  · exact (apiFails_ren hab hf (.two "$h" "$o" hh hv)
      (e := allocatedT (apiVar "$h") (apiVar "$o")) (by decide)).1 (by simpa [renSig_allocatedT, renSig_growsT, renSig_onlyModifiesT, renSig_locsObjectT, renSig_closedT, renSig_apiVar] using n1)
  · exact (apiHolds_ren hab hf (.two "$h" "$o" hh' hv)
      (e := allocatedT (apiVar "$h") (apiVar "$o")) (by decide)).1 (by simpa [renSig_allocatedT, renSig_growsT, renSig_onlyModifiesT, renSig_locsObjectT, renSig_closedT, renSig_apiVar] using n2)
  · refine (apiHolds_ren hab hf (.one "$o" hv)
      (e := .eq Core.coreLoc (tagOfT (apiVar "$o")) (arrayTagT t')) ?_).1 ?_
    · simp [LExpr.hasCon, tagOfT, apiCall, LExpr.mkApp, apiVar, arrayTagT, tagTy, compositeTy,
        LMonoTy.hasCon, LMonoTy.hasCon.list, LMonoTy.arrow, dynamicTy]
    · simpa [renSig_eq, renSig_tagOfT, renSig_apiVar, renSig_arrayTagT,
        boxSwapTy_eq_renCon t' ht] using n3
  · obtain ⟨o, ho, ho₀⟩ := isOfTy_exists_left hf (t := compositeTy) (by decide) ho'
    rw [renCon_compositeTy] at ho₀
    have ha := (apiHolds_ren hab hf (.two "$h" "$o" hh' ho)
      (e := allocatedT (apiVar "$h") (apiVar "$o")) (by decide)).2 ha'
    simp only [renSig_allocatedT, renSig_apiVar] at ha
    refine (n4 o ho₀ ha).imp (fun h₁ => ?_) fun h₁ => (valRen_inj ho hv).1 h₁
    exact (apiHolds_ren hab hf (.two "$h" "$o" hh ho)
      (e := allocatedT (apiVar "$h") (apiVar "$o")) (by decide)).1 (by simpa [renSig_allocatedT, renSig_growsT, renSig_onlyModifiesT, renSig_locsObjectT, renSig_closedT, renSig_apiVar] using h₁)
  · exact (apiHolds_ren hab hf (.two "$h" "$h'" hh hh')
      (e := growsT (apiVar "$h") (apiVar "$h'")) (by decide)).1 (by simpa [renSig_allocatedT, renSig_growsT, renSig_onlyModifiesT, renSig_locsObjectT, renSig_closedT, renSig_apiVar] using n5)
  · exact (apiHolds_ren hab hf (.two "$h" "$h'" hh hh')
      (e := onlyModifiesT (apiVar "$h") (apiVar "$h'") locsNoneT) (by decide)).1
      (by simpa [renSig_onlyModifiesT, renSig_locsNoneT, renSig_apiVar] using n6)
  · have e1 := apiEval_ren hab hf (.two "$h" "$o" hh' hv) (e := lengthReadT) (by decide)
    rw [renSig_lengthReadT, n7] at e1
    rcases option_rel_cases e1 with ⟨h1, -⟩ | ⟨w, w₁, h1, h2, hw⟩
    · cases h1
    · cases h1
      rw [h2]
      exact congrArg some ((valRen_inj hw hn).1 rfl)
  · exact heapClosed_ren hf (fun _ _ hr => hc.findField' hr) hc.elemTys_rel hh' n8

/-- An allocation of the input is simulated by the output's. -/
theorem new_sim {x : Core.Expression.Ident} {ty : TypeName} {inits inits' : List (FieldRef × Expr)}
    (hi : List.Rel₂ (fun p p' => p'.1 = p.1 ∧ ExprRel p.2 p'.2) inits inits') {md : MD}
    {cd : CompositeDecl} {v h₁ h' : SemValue} {σ₁ : Store} (h1 : Γ.findComposite? ty = some cd)
    (h2 : NewObj s.env.factory s.heap ty v h₁)
    (h3 : NewWrites Γ s.env.factory s.env.store s.heap v inits (listedFields Γ ty inits) h₁ h')
    (h4 : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x v)
    (h5 : UpdateState Core.Expression s.env.store x v σ₁)
    (h6 : ObjConstrained Γ s.env.factory h' v) :
    ∃ s₁', EvalIRCmd Γ' s' (.new x ty inits' md) s₁' [] ∧
      StRel { s with env := { s.env with store := σ₁ }, heap := h' } s₁' := by
  have hcd := List.mem_of_find?_eq_some h1
  have hn : cd.name = ty := by simpa using List.find?_some h1
  obtain ⟨v₀, h₀', hn', hv, hh⟩ := newObj_ren hs.fac hs.heap (hn ▸ (hc.boxNames cd hcd).1) h2
  obtain ⟨cd', hcd'⟩ := Option.isSome_iff_exists.1
    ((hc.findComposite_isSome ty).trans (Option.isSome_iff_exists.2 ⟨cd, h1⟩))
  obtain ⟨h'', hw', hh''⟩ :=
    hc.newWrites_ren hs.fac hs.store hs.heap hv hi (hc.listedFields_rel ty hi) hh h3
  obtain ⟨σ₁', hu, hσ₁⟩ := updateState_ren hs.store hv h5
  exact ⟨_, .new hcd' hn' hw' ((valueOfStoredTy_ren hs.fac hs.store hv).1 h4) hu
    (hc.objConstrained_ren hs.fac hh'' hv h6), ⟨hs.fac, hσ₁, hh'', hs.tags, hs.exn, hs.times⟩⟩

/-- A value an expression of the input evaluates to in the view of the state has a related value
of the related expression of the output. -/
theorem ceval_view_some {e e' : Expr} (he : ExprRel e e') {v : SemValue}
    (h : Sem.ceval Γ s.env.factory s.view e = some v) :
    ∃ v', Sem.ceval Γ' s'.env.factory s'.view e' = some v' ∧
      ValRen boxTy dynamicTy s.env.factory.model.tcInterp v v' := by
  rcases option_rel_cases (hc.ceval hs.fac hs.view he) with ⟨h1, -⟩ | ⟨v₁, v', h1, h2, hv⟩
  · rw [h] at h1; cases h1
  · rw [h] at h1; cases h1; exact ⟨v', h2, hv⟩

/-- A write of a location of the input is simulated by the output's, of a related value at the
related location. -/
theorem writeLoc_sim {loc loc' : Location}
    (hl : mapLocExprs (sigExpr boxTy dynamicTy boxOp) loc' = mapLocExprs (sigExpr boxTy boxTy id) loc)
    (hd : ∀ x ∈ loc'.exprs, Expr.hasCon dynamicTy x = false) {v v' : SemValue}
    (hv : ValRen boxTy dynamicTy s.env.factory.model.tcInterp v v') {s₁ : CState}
    (h : CState.WriteLoc Γ s.env.factory s loc v s₁) :
    ∃ s₁', CState.WriteLoc Γ' s'.env.factory s' loc' v' s₁' ∧ StRel s₁ s₁' := by
  cases h with
  | field h1 h2 h5 h4 h6 h7 h8 =>
  rcases loc' with _ | ⟨r', fr⟩ | _ <;>
    simp only [mapLocExprs, reduceCtorEq, Location.field.injEq] at hl
  obtain ⟨hr, rfl⟩ := hl
  obtain ⟨o', ho', ho⟩ := hc.ceval_view_some hs ⟨hr, hd r' (by simp [Location.exprs])⟩ h1
  obtain ⟨d', hd', hty, hnd, hnm⟩ := hc.findField h5
  obtain ⟨hdt, hdn⟩ := hc.findField_declTy h5 hd'
  have ha := (apiHolds_ren box_reserved hs.fac (.two "$h" "$o" hs.heap ho)
    (e := allocatedT (apiVar "$h") (apiVar "$o")) (by decide)).1
    (by simpa [renSig_allocatedT, renSig_apiVar] using h2)
  have hwc : (writeT (fieldMonoTy Γ' d') (apiVar "$h") (apiVar "$o")
      (fieldConst fr (fieldMonoTy Γ' d')) (apiVar "$w")).hasCon dynamicTy = false := by
    simp [LExpr.hasCon, writeT, apiCall, LExpr.mkApp, apiVar, fieldConst, fieldTy, heapTy,
      compositeTy, LMonoTy.hasCon, LMonoTy.hasCon.list, LMonoTy.arrow]
    simpa [dynamicTy] using hnd
  have hrel := apiEval_ren box_reserved hs.fac (.three "$h" "$o" "$w" hs.heap ho hv) hwc
  simp only [renSig_writeT, renSig_apiVar, renSig_fieldConst _ hnm, ← hty, h7] at hrel
  rcases option_rel_cases hrel with ⟨h8, -⟩ | ⟨h₁, h'', h8, h9, hh⟩
  · cases h8
  cases h8
  exact ⟨_, .field ho' ha hd' ((safeRef_ren hs.fac hs.heap hv).1 h4)
    ((isOfTy_ren hs.fac hv hnd).1 (hty ▸ h6)) h9
    (hc.checkedConstraint_ren hs.fac hdn hv (hdt ▸ h8)),
    ⟨hs.fac, hs.store, hh, hs.tags, hs.exn, hs.times⟩⟩

omit hc hs in
/-- Cortex evaluates a variable as the store binds it. -/
theorem cortex_evalVar (f : Fac) : WellFormedSemanticEvalVar (P := CortexExpression) f := by
  intro e x σ hσ he
  simp only [HasFvar.getFvar] at he
  split at he
  · cases he
    rw [CortexExpression.eval_of_toCore? f σ rfl]
    exact Core.coreEvaluator_WellFormedSemanticEvalVar f _ _ σ hσ rfl
  · cases he

/-- **A write of a location that is not a variable of the input is simulated by the related
command of the output.** -/
theorem setLoc_sim {loc : Location} {rhs : ExprOrNondet CortexExpression}
    {md : MetaData CortexExpression} {c' : IRCmd} {s₁ : CState}
    (hk : CmdRel (.cmd (.set loc rhs md)) c') (hn : CortexExpression.toIdent? loc = none)
    (h : EvalCLoc Γ s.env.factory s (.set loc rhs md) s₁ []) :
    ∃ s₁', EvalIRCmd Γ' s' c' s₁' [] ∧ StRel s₁ s₁' := by
  obtain ⟨k', rfl, h1, hd⟩ := cmdRel_cmd hk
  rcases k' with ⟨_, _, _, _⟩ | ⟨loc', rhs', md'⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    simp only [sigCmd, mapBaseCmd, reduceCtorEq, Cmd.set.injEq] at h1
  obtain ⟨hl, hr, rfl⟩ := h1
  have hld : ∀ x ∈ loc'.exprs, Expr.hasCon dynamicTy x = false := by
    rcases rhs' with _ | _
    · exact hd.1
    · exact hd
  have hn' : CortexExpression.toIdent? loc' = none := by
    rcases loc' with x | _ | _ | _
    · rcases loc with y | _ | _ | _ <;> simp_all [mapLocExprs, Location.toIdent?]
    all_goals rfl
  rcases h with hb | ⟨_, hev, hw, -⟩ | ⟨_, hw, -⟩
  · exact (EvalCmdStateE.not_set_loc hn hb).elim
  · rcases rhs' with e' | _ <;>
      simp only [mapExprOrNondet, reduceCtorEq, ExprOrNondet.det.injEq] at hr
    obtain ⟨v', hv', hvv⟩ := hc.ceval_view_some hs ⟨hr, hd.2⟩ hev
    obtain ⟨s₁', hw', hs₁⟩ := hc.writeLoc_sim hs hl hld hvv hw
    exact ⟨s₁', .setLoc hn' (.eval_set_loc hn' hv' hw' (cortex_evalVar _)), hs₁⟩
  · rcases rhs' with _ | _ <;> simp only [mapExprOrNondet, reduceCtorEq] at hr
    obtain ⟨v', hvv⟩ : ∃ v', ValRen boxTy dynamicTy s.env.factory.model.tcInterp _ v' := by
      cases hw with
      | field _ _ h5 _ h6 _ _ =>
        obtain ⟨d', -, hty, hnd, -⟩ := hc.findField h5
        obtain ⟨v', hvv, -⟩ := isOfTy_exists_right hs.fac hnd (by rw [← hty]; exact h6)
        exact ⟨v', hvv⟩
    obtain ⟨s₁', hw', hs₁⟩ := hc.writeLoc_sim hs hl hld hvv hw
    exact ⟨s₁', .setLoc hn' (.eval_set_loc_nondet hn' hw' (cortex_evalVar _)), hs₁⟩

/-- A throw of the input is simulated by the output's. -/
theorem throw_sim {e e' : Expr} (he : ExprRel e e') {md : MD} {v : SemValue}
    (h1 : Sem.ceval Γ s.env.factory s.env.store e = some v)
    (h2 : SafeRef s.env.factory s.heap v) :
    ∃ s₁', EvalIRCmd Γ' s' (.throw e' md) s₁' [] ∧ StRel { s with exn := some v } s₁' := by
  obtain ⟨v', hv', hv⟩ := hc.ceval_some hs he h1
  exact ⟨_, .throw hv' ((safeRef_ren hs.fac hs.heap hv).1 h2),
    ⟨hs.fac, hs.store, hs.heap, hs.tags, .some hv, hs.times⟩⟩

omit hc in
/-- A write of a Boolean to a variable of the input is simulated by the output's. -/
private theorem boolWrite_sim {x : Core.Expression.Ident} {b : Bool} {σ₁ : Store}
    (h4 : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x
      (SemValue.ofBool s.env.factory.model.tcInterp b))
    (h5 : UpdateState Core.Expression s.env.store x
      (SemValue.ofBool s.env.factory.model.tcInterp b) σ₁) :
    ∃ σ₁', HasVal.valueOfStoredTy (P := Core.Expression) s'.env.factory s'.env.store x
        (SemValue.ofBool s'.env.factory.model.tcInterp b) ∧
      UpdateState Core.Expression s'.env.store x
        (SemValue.ofBool s'.env.factory.model.tcInterp b) σ₁' ∧
      StRel { s with env := { s.env with store := σ₁ } }
        { s' with env := { s'.env with store := σ₁' } } := by
  have hvb := valRen_ofBool (tc := s.env.factory.model.tcInterp) b
  rw [← hs.fac.model.tc] at hvb
  obtain ⟨σ₁', hu, hσ₁⟩ := updateState_ren hs.store hvb h5
  exact ⟨σ₁', (valueOfStoredTy_ren hs.fac hs.store hvb).1 h4, hu,
    ⟨hs.fac, hσ₁, hs.heap, hs.tags, hs.exn, hs.times⟩⟩

/-- A type test of the input is simulated by the output's. -/
theorem instanceOf_sim {x : Core.Expression.Ident} {obj obj' : Expr} (ho : ExprRel obj obj')
    {ty ty' : LTy} (hty : sigLTy boxTy dynamicTy ty' = ty) (htd : ltyHasCon dynamicTy ty' = false)
    {md : MD} {v : SemValue} {mty : LMonoTy} {b : Bool} {σ₁ : Store}
    (h1 : LTy.toMonoType? ty = some mty)
    (h2 : Sem.ceval Γ s.env.factory s.env.store obj = some v)
    (h3 : TypeTest Γ s.env.factory v mty b)
    (h4 : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x
      (SemValue.ofBool s.env.factory.model.tcInterp b))
    (h5 : UpdateState Core.Expression s.env.store x
      (SemValue.ofBool s.env.factory.model.tcInterp b) σ₁) :
    ∃ s₁', EvalIRCmd Γ' s' (.instanceOf x obj' ty' md) s₁' [] ∧
      StRel { s with env := { s.env with store := σ₁ } } s₁' := by
  obtain ⟨v', hv', hv⟩ := hc.ceval_some hs ho h2
  rcases ty' with ⟨_ | ⟨y, ys⟩, m'⟩
  · subst hty
    simp only [sigLTy, mapLTyTys, sigTy, LTy.toMonoType?, Option.some.injEq] at h1
    subst h1
    have hm' : m'.hasCon dynamicTy = false := htd
    obtain ⟨d, hd, rfl⟩ := h3
    rw [hc.semDynTy hs hv, Option.map_eq_some_iff] at hd
    obtain ⟨d', hd', rfl⟩ := hd
    rw [← boxSwapTy_eq_renCon m' hm', ← hc.isSubtypeTy_swap] at h4 h5
    obtain ⟨σ₁', h4', hu, hσ₁⟩ := boolWrite_sim hs h4 h5
    exact ⟨_, .instanceOf rfl hv' ⟨d', hd', rfl⟩ h4' hu, hσ₁⟩
  · subst hty
    simp [sigLTy, mapLTyTys, LTy.toMonoType?] at h1

omit hc hs in
/-- An element type of the input, related to one of the output. -/
private theorem elemTy_rel {ety ety' : LTy} (hty : sigLTy boxTy dynamicTy ety' = ety)
    (htd : ltyHasCon dynamicTy ety' = false) {t : LMonoTy} (h1 : LTy.toMonoType? ety = some t) :
    ∃ t', ety' = .forAll [] t' ∧ t = t'.renCon boxTy dynamicTy ∧ t'.hasCon dynamicTy = false := by
  rcases ety' with ⟨_ | ⟨y, ys⟩, t'⟩
  · subst hty
    simp only [sigLTy, mapLTyTys, sigTy, LTy.toMonoType?, Option.some.injEq] at h1
    exact ⟨t', rfl, h1.symm, htd⟩
  · subst hty
    simp [sigLTy, mapLTyTys, LTy.toMonoType?] at h1

/-- An allocation of an array of the input is simulated by the output's. -/
theorem newArray_sim {x : Core.Expression.Ident} {ety ety' : LTy}
    (hty : sigLTy boxTy dynamicTy ety' = ety) (htd : ltyHasCon dynamicTy ety' = false)
    {len len' : Expr} (hl : ExprRel len len') {md : MD} {t : LMonoTy} {n v h' : SemValue}
    {σ₁ : Store} (h1 : LTy.toMonoType? ety = some t) (h2 : arrayTy t ∈ arrayTys Γ)
    (h3 : ElemInhabited Γ s.env.factory t)
    (h4 : Sem.ceval Γ s.env.factory s.env.store len = some n) (h5 : IsOfTy s.env.factory n .int)
    (h6 : NewArr Γ s.env.factory s.heap t n v h')
    (h7 : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x v)
    (h8 : UpdateState Core.Expression s.env.store x v σ₁) :
    ∃ s₁' evs', EvalIRCmd Γ' s' (.newArray x ety' len' md) s₁' evs' ∧
      StRel { s with env := { s.env with store := σ₁ }, heap := h' } s₁' ∧
      EvRel (negLenEvents Γ s.env.factory n md) evs' := by
  obtain ⟨t', rfl, rfl, ht⟩ := elemTy_rel hty htd h1
  obtain ⟨n', hn', hn⟩ := hc.ceval_some hs hl h4
  obtain ⟨v₀, h₀', ha', hv, hh⟩ := hc.newArr_ren hs ht hn h6
  obtain ⟨σ₁', hu, hσ₁⟩ := updateState_ren hs.store hv h8
  exact ⟨_, _, .newArray rfl ((hc.arrayTy_mem ht).1 h2) (hc.elemInhabited_ren hs.fac ht h3) hn'
    ((isOfTy_ren hs.fac hn (t := .int) (by decide)).1 (by rwa [renCon_intTy])) ha'
    ((valueOfStoredTy_ren hs.fac hs.store hv).1 h7) hu,
    ⟨hs.fac, hσ₁, hh, hs.tags, hs.exn, hs.times⟩,
    hc.negLenEvents_ren hs.fac hn md⟩

omit hc in
/-- An allocated object of the input is one of the output, for a related object. -/
private theorem alloc_sim {v v' : SemValue}
    (hv : ValRen boxTy dynamicTy s.env.factory.model.tcInterp v v')
    (h2 : apiHolds s.env.factory [("$h", s.heap), ("$o", v)]
      (allocatedT (apiVar "$h") (apiVar "$o"))) :
    apiHolds s'.env.factory [("$h", s'.heap), ("$o", v')]
      (allocatedT (apiVar "$h") (apiVar "$o")) :=
  (apiHolds_ren box_reserved hs.fac (.two "$h" "$o" hs.heap hv)
    (e := allocatedT (apiVar "$h") (apiVar "$o")) (by decide)).1
    (by simpa [renSig_allocatedT, renSig_apiVar] using h2)

/-- A read of an element of the input is simulated by the output's. -/
theorem readElem_sim {x : Core.Expression.Ident} {arr arr' idx idx' : Expr} (ha : ExprRel arr arr')
    (hi : ExprRel idx idx') {ety ety' : LTy} (hty : sigLTy boxTy dynamicTy ety' = ety)
    (htd : ltyHasCon dynamicTy ety' = false) {md : MD} {a i w : SemValue} {t : LMonoTy}
    {σ₁ : Store}
    (h1 : Sem.ceval Γ s.env.factory s.env.store arr = some a)
    (h3 : apiHolds s.env.factory [("$h", s.heap), ("$o", a)]
      (allocatedT (apiVar "$h") (apiVar "$o")))
    (h4 : Sem.ceval Γ s.env.factory s.env.store idx = some i) (h5 : IsOfTy s.env.factory i .int)
    (h6 : LTy.toMonoType? ety = some t) (h7 : arrayTy t ∈ arrayTys Γ)
    (h8 : apiEval s.env.factory [("$h", s.heap), ("$o", a), ("$i", i)]
      (elemReadT (Sem.eraseMono Γ t)) = some w)
    (h9 : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x w)
    (h10 : UpdateState Core.Expression s.env.store x w σ₁) :
    ∃ s₁' evs', EvalIRCmd Γ' s' (.readElem x arr' idx' ety' md) s₁' evs' ∧
      StRel { s with env := { s.env with store := σ₁ } } s₁' ∧
      EvRel (boundsEvents Γ s.env.factory s.env.store s.heap arr idx md) evs' := by
  obtain ⟨t', rfl, rfl, ht⟩ := elemTy_rel hty htd h6
  obtain ⟨a', ha', hav⟩ := hc.ceval_some hs ha h1
  have hal := alloc_sim hs hav h3
  obtain ⟨i', hi', hiv⟩ := hc.ceval_some hs hi h4
  have hrel := apiEval_ren box_reserved hs.fac (.three "$h" "$o" "$i" hs.heap hav hiv)
    (hasCon_elemReadT (hasCon_eraseMono (by decide) hc.constrainedDyn ht))
  rw [renSig_elemReadT, ← hc.eraseMono ht, h8] at hrel
  rcases option_rel_cases hrel with ⟨h11, -⟩ | ⟨w₁, w', h11, h12, hw⟩
  · cases h11
  cases h11
  obtain ⟨σ₁', hu, hσ₁⟩ := updateState_ren hs.store hw h10
  exact ⟨_, _, .readElem ha' hal hi'
    ((isOfTy_ren hs.fac hiv (t := .int) (by decide)).1 (by rwa [renCon_intTy])) rfl
    ((hc.arrayTy_mem ht).1 h7) h12 ((valueOfStoredTy_ren hs.fac hs.store hw).1 h9) hu,
    ⟨hs.fac, hσ₁, hs.heap, hs.tags, hs.exn, hs.times⟩,
    hc.boundsEvents_ren hs.fac hs.store hs.heap ha hi md⟩

omit hs in
/-- The checks of the constraint of related element types on related values are related. -/
theorem elemCheck_rel {t' : LMonoTy} (ht : t'.hasCon dynamicTy = false) {rhs rhs' : Expr}
    (hr : ExprRel rhs rhs') (md : MD) :
    List.Rel₂ BaseRel (checkOf Γ true (Cortex.mangle (t'.renCon boxTy dynamicTy)) rhs md)
      (checkOf Γ' true (Cortex.mangle t') rhs' md) := by
  have e1 := checkOf_sig boxOp hc.names hc.sigStable opsKept_boxOp true (Cortex.mangle t') rhs' md
  have e2 := checkOf_sig id hc.namesId (sigStable_refl boxTy Γ) ⟨rfl, rfl, rfl, rfl⟩ true
    (Cortex.mangle t') rhs md
  rw [hr.1, hc.readBack, e2] at e1
  have hrel := rel₂_of_map_eq e1.symm fun k hk => cmdDynFree_of
    (checkOf_dynFree hc.constraintsDyn hc.constrainedDyn true _ hr.2 md k hk)
  by_cases hm : Cortex.mangle (t'.renCon boxTy dynamicTy) = Cortex.mangle t'
  · rw [hm]; exact hrel
  · have hst := hc.mangle t' ht hm
    have hn : Γ'.constrained.map (·.name) = Γ.constrained.map (·.name) := by
      have h := congrArg (fun X : UnorderedProgram => X.constrained.map (·.name)) hc.readBack
      simpa [sigCtx, Function.comp_def] using h
    rw [checkOf_none (fun k hk => (hst k hk).1), checkOf_none (Γ := Γ) fun k hk => ?_]
    · exact .nil
    · have hm₁ : k.name ∈ Γ'.constrained.map (·.name) := hn ▸ List.mem_map_of_mem hk
      obtain ⟨k', hk', hkn⟩ := List.mem_map.1 hm₁
      exact hkn ▸ (hst k' hk').2

/-- A write of an element of the input is simulated by the output's. -/
theorem writeElem_sim {arr arr' idx idx' rhs rhs' : Expr} (ha : ExprRel arr arr')
    (hi : ExprRel idx idx') (hr : ExprRel rhs rhs') {ety ety' : LTy}
    (hty : sigLTy boxTy dynamicTy ety' = ety) (htd : ltyHasCon dynamicTy ety' = false) {md : MD}
    {a i w h' : SemValue} {t : LMonoTy}
    (h1 : Sem.ceval Γ s.env.factory s.env.store arr = some a)
    (h3 : apiHolds s.env.factory [("$h", s.heap), ("$o", a)]
      (allocatedT (apiVar "$h") (apiVar "$o")))
    (h4 : Sem.ceval Γ s.env.factory s.env.store idx = some i) (h5 : IsOfTy s.env.factory i .int)
    (h6 : Sem.ceval Γ s.env.factory s.env.store rhs = some w) (h7 : SafeRef s.env.factory s.heap w)
    (h8 : LTy.toMonoType? ety = some t) (h9 : arrayTy t ∈ arrayTys Γ)
    (h10 : IsOfTy s.env.factory w (Sem.eraseMono Γ t))
    (h11 : apiEval s.env.factory [("$h", s.heap), ("$o", a), ("$i", i), ("$w", w)]
      (elemWriteT (Sem.eraseMono Γ t)) = some h') :
    ∃ s₁' evs', EvalIRCmd Γ' s' (.writeElem arr' idx' rhs' ety' md) s₁' evs' ∧
      StRel { s with heap := h' } s₁' ∧
      EvRel (boundsEvents Γ s.env.factory s.env.store s.heap arr idx md ++
        checkEvents Γ (checkOf Γ true (Cortex.mangle t) rhs md) s.env.factory
          (heapStore s.env.store s.heap)) evs' := by
  obtain ⟨t', rfl, rfl, ht⟩ := elemTy_rel hty htd h8
  obtain ⟨a', ha', hav⟩ := hc.ceval_some hs ha h1
  have hal := alloc_sim hs hav h3
  obtain ⟨i', hi', hiv⟩ := hc.ceval_some hs hi h4
  obtain ⟨w', hw', hwv⟩ := hc.ceval_some hs hr h6
  have hed := hasCon_eraseMono (by decide) hc.constrainedDyn ht
  have hrel := apiEval_ren box_reserved hs.fac
    (bs := [("$h", s.heap), ("$o", a), ("$i", i), ("$w", w)])
    (bs' := [("$h", s'.heap), ("$o", a'), ("$i", i'), ("$w", w')])
    (.cons ⟨rfl, hs.heap⟩ (.cons ⟨rfl, hav⟩ (.cons ⟨rfl, hiv⟩ (.cons ⟨rfl, hwv⟩ .nil))))
    (hasCon_elemWriteT hed)
  rw [renSig_elemWriteT, ← hc.eraseMono ht, h11] at hrel
  rcases option_rel_cases hrel with ⟨h12, -⟩ | ⟨h₁, h'', h12, h13, hh⟩
  · cases h12
  cases h12
  rw [hc.eraseMono ht] at h10
  exact ⟨_, _, .writeElem ha' hal hi'
    ((isOfTy_ren hs.fac hiv (t := .int) (by decide)).1 (by rwa [renCon_intTy])) hw'
    ((safeRef_ren hs.fac hs.heap hwv).1 h7) rfl ((hc.arrayTy_mem ht).1 h9)
    ((isOfTy_ren hs.fac hwv hed).1 h10) h13, ⟨hs.fac, hs.store, hh, hs.tags, hs.exn, hs.times⟩,
    EvRel.append (hc.boundsEvents_ren hs.fac hs.store hs.heap ha hi md)
      (hc.checkEvents_ren (hc.elemCheck_rel ht hr md) hs.fac
        (storeRen_heapStore hs.store hs.heap))⟩

/-- A read of the length of an array of the input is simulated by the output's. -/
theorem arrayLength_sim {x : Core.Expression.Ident} {arr arr' : Expr} (ha : ExprRel arr arr')
    {md : MD} {a n : SemValue} {σ₁ : Store}
    (h1 : Sem.ceval Γ s.env.factory s.env.store arr = some a)
    (h3 : apiHolds s.env.factory [("$h", s.heap), ("$o", a)]
      (allocatedT (apiVar "$h") (apiVar "$o")))
    (h4 : apiEval s.env.factory [("$h", s.heap), ("$o", a)] lengthReadT = some n)
    (h5 : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x n)
    (h6 : UpdateState Core.Expression s.env.store x n σ₁) :
    ∃ s₁', EvalIRCmd Γ' s' (.arrayLength x arr' md) s₁' [] ∧
      StRel { s with env := { s.env with store := σ₁ } } s₁' := by
  obtain ⟨a', ha', hav⟩ := hc.ceval_some hs ha h1
  have hal := alloc_sim hs hav h3
  have hrel := apiEval_ren box_reserved hs.fac (.two "$h" "$o" hs.heap hav) (e := lengthReadT)
    (by decide)
  rw [renSig_lengthReadT, h4] at hrel
  rcases option_rel_cases hrel with ⟨h7, -⟩ | ⟨n₁, n', h7, h8, hn⟩
  · cases h7
  cases h7
  obtain ⟨σ₁', hu, hσ₁⟩ := updateState_ren hs.store hn h6
  exact ⟨_, .arrayLength ha' hal h8 ((valueOfStoredTy_ren hs.fac hs.store hn).1 h5) hu,
    ⟨hs.fac, hσ₁, hs.heap, hs.tags, hs.exn, hs.times⟩⟩

omit hc hs in
/-- The element type of an array type with `$Box` and `$Dynamic` exchanged is the element type
with them exchanged. -/
private theorem arrayElem_swap (u : LMonoTy) :
    arrayElem? (boxSwapTy u) = (arrayElem? u).map boxSwapTy := by
  rcases u with _ | ⟨n, _ | ⟨e, _ | ⟨e', es⟩⟩⟩ | _ <;>
    simp only [boxSwapTy, boxSwapTy.map, ↓reduceIte, reduceCtorEq] <;>
    first | rfl | skip
  all_goals by_cases hn : n = "Array" <;> simp [arrayElem?, hn, boxSwapName, boxTy, dynamicTy]

/-- A test of a component of the input is simulated by the output's. -/
theorem componentTest_ren {v v' a a' : SemValue}
    (hv : ValRen boxTy dynamicTy s.env.factory.model.tcInterp v v')
    (ha : ValRen boxTy dynamicTy s.env.factory.model.tcInterp a a') {b : Bool}
    (h : ComponentTest Γ s.env.factory v a b) : ComponentTest Γ' s'.env.factory v' a' b := by
  rcases h with ⟨hn, rfl⟩ | ⟨d, hd, rfl⟩
  · exact .inl ⟨(isNullV hs hv).1 hn, rfl⟩
  · rw [hc.semDynTy hs hv, Option.map_eq_some_iff] at hd
    obtain ⟨d', hd', rfl⟩ := hd
    refine .inr ⟨d', hd', ?_⟩
    rw [hc.semDynTy hs ha]
    cases Sem.semDynTy Γ' s'.env.factory a' with
    | none => rfl
    | some u =>
      simp only [Option.map_some, Option.bind_some, arrayElem_swap]
      cases arrayElem? u with
      | none => rfl
      | some e =>
        simp only [Option.map_some, Option.any_some, Function.comp_apply, hc.componentOf_swap,
          ← hc.isSubtypeTy_swap]

/-- A test of a component of the input is simulated by the output's. -/
theorem instanceOfComponent_sim {x : Core.Expression.Ident} {obj obj' arr arr' : Expr}
    (ho : ExprRel obj obj') (ha : ExprRel arr arr') {md : MD} {v a : SemValue} {b : Bool}
    {σ₁ : Store}
    (h1 : Sem.ceval Γ s.env.factory s.env.store obj = some v)
    (h2 : Sem.ceval Γ s.env.factory s.env.store arr = some a)
    (h3 : ComponentTest Γ s.env.factory v a b)
    (h4 : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x
      (SemValue.ofBool s.env.factory.model.tcInterp b))
    (h5 : UpdateState Core.Expression s.env.store x
      (SemValue.ofBool s.env.factory.model.tcInterp b) σ₁) :
    ∃ s₁', EvalIRCmd Γ' s' (.instanceOfComponent x obj' arr' md) s₁' [] ∧
      StRel { s with env := { s.env with store := σ₁ } } s₁' := by
  obtain ⟨v', hv', hvv⟩ := hc.ceval_some hs ho h1
  obtain ⟨a', ha', hav⟩ := hc.ceval_some hs ha h2
  obtain ⟨σ₁', h4', hu, hσ₁⟩ := boolWrite_sim hs h4 h5
  exact ⟨_, .instanceOfComponent hv' ha' (hc.componentTest_ren hs hvv hav h3) h4' hu, hσ₁⟩

end CtxRen

/-! ## Procedures -/

/-- A pointwise relation implies a weaker one pointwise. -/
theorem rel₂_imp {α β : Type _} {R S : α → β → Prop} (hRS : ∀ a b, R a b → S a b) :
    ∀ {l : List α} {l' : List β}, List.Rel₂ R l l' → List.Rel₂ S l l'
  | _, _, .nil => .nil
  | _, _, .cons h hl => .cons (hRS _ _ h) (rel₂_imp hRS hl)

/-- The precondition `p'` of the output is the input's `p` with its condition read back. -/
@[expose] def PreRel (p p' : Precondition) : Prop :=
  p'.md = p.md ∧ p'.free = p.free ∧ ExprRel p.cond p'.cond

/-- The procedure `p'` of the output reads back as the input's `p` with its metadata reset, and
mentions no `$Dynamic` in its parameters' types, its contract and its body. -/
structure ProcRen (p p' : Procedure) : Prop where
  /-- `p'` reads back as `p`. -/
  sig : sigProc boxTy dynamicTy boxOp p' = sigProc boxTy boxTy id p
  /-- The parameters' types mention no `$Dynamic`. -/
  params : ∀ xt ∈ p'.inputs ++ p'.outputs, ltyHasCon dynamicTy xt.2 = false
  /-- The preconditions mention no `$Dynamic`. -/
  requires : ∀ pre ∈ p'.requires, pre.cond.hasCon dynamicTy = false
  /-- The postconditions mention no `$Dynamic`. -/
  ensures : ∀ post ∈ p'.ensures, post.cond.hasCon dynamicTy = false
  /-- The body mentions no `$Dynamic`. -/
  body : ∀ b, p'.body = some b → BodyDynFree b

namespace ProcRen

variable {p p' : Procedure} (h : ProcRen p p')
include h

/-- Related procedures have the same name. -/
theorem name : p'.name = p.name := by simpa [sigProc] using congrArg Procedure.name h.sig

/-- Related procedures have the same `throws` clause. -/
theorem throws : p'.throws = p.throws := by simpa [sigProc] using congrArg Procedure.throws h.sig

/-- Related procedures have the same metadata. -/
theorem md : p'.md = p.md := by simpa [sigProc] using congrArg Procedure.md h.sig

/-- Related procedures have the same `modifies` clause. -/
theorem modifies : p'.modifies = p.modifies := by
  simpa [sigProc] using congrArg Procedure.modifies h.sig

/-- The inputs of related procedures, with their types read back. -/
theorem inputs : p'.inputs.map (fun (x, t) => (x, sigLTy boxTy dynamicTy t)) = p.inputs := by
  have := congrArg Procedure.inputs h.sig
  simpa [sigProc, sigLTy_box] using this

/-- The outputs of related procedures, with their types read back. -/
theorem outputs : p'.outputs.map (fun (x, t) => (x, sigLTy boxTy dynamicTy t)) = p.outputs := by
  have := congrArg Procedure.outputs h.sig
  simpa [sigProc, sigLTy_box] using this

/-- Related procedures have inputs of the same names. -/
theorem inputNames : p'.inputs.map Prod.fst = p.inputs.map Prod.fst := by
  rw [← h.inputs, List.map_map]; rfl

/-- Related procedures have outputs of the same names. -/
theorem outputNames : p'.outputs.map Prod.fst = p.outputs.map Prod.fst := by
  rw [← h.outputs, List.map_map]; rfl

/-- The bodies of related procedures read back alike. -/
theorem bodies :
    p'.body.map (sigBody boxTy dynamicTy boxOp) = p.body.map (sigBody boxTy boxTy id) :=
  congrArg Procedure.body h.sig

/-- A body of the input's procedure has a related body of the output's. -/
theorem body_some {b : Body} (hb : p.body = some b) : ∃ b', p'.body = some b' ∧ BodyRel b b' := by
  have hm := h.bodies
  rw [hb] at hm
  cases hb' : p'.body with
  | none => rw [hb'] at hm; cases hm
  | some b' =>
    rw [hb'] at hm
    exact ⟨b', rfl, Option.some.inj hm, h.body b' hb'⟩

/-- Related procedures are both abstract or both not. -/
theorem isAbstract : p'.isAbstract = p.isAbstract := by
  have hm := h.bodies
  simp only [Procedure.isAbstract]
  cases hb : p.body with
  | none =>
    rw [hb] at hm
    cases hb' : p'.body with
    | none => rfl
    | some b' => rw [hb'] at hm; cases hm
  | some b =>
    obtain ⟨b', hb', hr⟩ := h.body_some hb
    rw [hb']
    have := congrArg Body.isOpaque hr.1
    simpa [sigBody, mapBody] using this

/-- The preconditions of related procedures are related. -/
theorem requires_rel : List.Rel₂ PreRel p.requires p'.requires := by
  have hm := congrArg Procedure.requires h.sig
  simp only [sigProc] at hm
  have hr := rel₂_of_map_eq (P := fun pre : Precondition => pre.cond.hasCon dynamicTy = false)
    hm h.requires
  refine rel₂_imp (fun pre pre' hp => ?_) hr
  obtain ⟨he, hd⟩ := hp
  simp only [Precondition.mk.injEq] at he
  exact ⟨he.2.1, he.2.2, he.1, hd⟩

/-- The postconditions of related procedures are related. -/
theorem ensures_rel : List.Rel₂ PostRel p.ensures p'.ensures := by
  have hm := congrArg Procedure.ensures h.sig
  simp only [sigProc] at hm
  have hr := rel₂_of_map_eq (P := fun post : Postcondition => post.cond.hasCon dynamicTy = false)
    hm h.ensures
  refine rel₂_imp (fun post post' hp => ?_) hr
  obtain ⟨he, hd⟩ := hp
  simp only [Postcondition.mk.injEq] at he
  exact ⟨he.1, he.2.2.1, he.2.2.2, he.2.1, hd⟩

end ProcRen

/-! ## Entry values and contract events -/

/-- The contexts have globals of the same names. -/
theorem CtxRen.globalNames {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ') :
    Γ'.globals.map Prod.fst = Γ.globals.map Prod.fst := by
  have h := congrArg (fun X : UnorderedProgram => X.globals.map Prod.fst) hc.readBack
  simpa [sigCtx, List.map_map, Function.comp_def] using h

/-- The entry values of contexts with globals of the same names agree. -/
theorem entryOld_congr {Γ Γ' : UnorderedProgram}
    (h : Γ'.globals.map Prod.fst = Γ.globals.map Prod.fst) : entryOld Γ' = entryOld Γ := by
  funext ins outs σ x
  simp only [entryOld, h]

/-- The entry values of related stores are related. -/
theorem entryOld_ren (Γ : UnorderedProgram) (ins outs : List Core.Expression.Ident)
    (hσ : StoreRen boxTy dynamicTy f σ σ') :
    StoreRen boxTy dynamicTy f (entryOld Γ ins outs σ) (entryOld Γ ins outs σ') := by
  intro x
  simp only [entryOld]
  split
  · exact hσ _
  · split
    · exact hσ x
    · exact .none

/-- The stores a postcondition reads from related entry values and stores are related. -/
theorem postStore_ren {old old' : Store} (ho : StoreRen boxTy dynamicTy f old old')
    (hσ : StoreRen boxTy dynamicTy f σ σ') :
    StoreRen boxTy dynamicTy f (postStore old σ) (postStore old' σ') := by
  intro x
  simp only [postStore]
  rcases option_rel_cases (ho x) with ⟨h1, h2⟩ | ⟨v, v', h1, h2, hv⟩
  · rw [h1, h2]; exact hσ x
  · rw [h1, h2]; exact .some hv

/-- Filtering related postconditions by being free keeps them related. -/
theorem rel₂_filter_free {l l' : List Postcondition} (h : List.Rel₂ PostRel l l') :
    List.Rel₂ PostRel (l.filter (!·.free)) (l'.filter (!·.free)) := by
  induction h with
  | nil => exact .nil
  | cons hp _ ih =>
    rename_i a b _ _
    simp only [List.filter_cons, hp.2.2.1]
    split
    · exact .cons hp ih
    · exact ih

namespace CtxRen

variable {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ')
include hc

/-- **The postcondition events of a normal return are related**, for related postconditions,
from related entry stores, at related states of the entry stores' factory. -/
theorem ensuresEvents_ren {F : Fac} {ens ens' : List Postcondition}
    (he : List.Rel₂ PostRel ens ens') (ins outs : List Core.Expression.Ident) {σ₀ σ₀' : Store}
    (hσ₀ : StoreRen boxTy dynamicTy F σ₀ σ₀') {s s' : CState} (hs : StRel s s')
    (hF : s.env.factory = F) :
    EvRel (ensuresEvents Γ ens ins outs σ₀ s) (ensuresEvents Γ' ens' ins outs σ₀' s') := by
  subst hF
  simp only [ensuresEvents, postEventsAt, entryOld_congr hc.globalNames]
  refine rel₂_map (fun post post' hp => ?_) (rel₂_filter_free he)
  obtain ⟨hl, hm, -, he⟩ := hp
  exact ⟨hs.fac, hl, congrArg MetaData.toCore hm, CExprRel.eval (hc.eraseRel he) hs.fac
    (postStore_ren (entryOld_ren Γ _ _ hσ₀) (hs.times.bind (storeRen_bindHeap hs.store hs.heap)))⟩

/-- **The precondition events of calls of related procedures are related**, at related entry
stores. -/
theorem requiresEvents_ren {p p' : Procedure} (hp : ProcRen p p') (md : MD)
    (hf : FacRen boxTy dynamicTy boxOp f f') (hσ : StoreRen boxTy dynamicTy f σ σ') :
    EvRel (requiresEvents Γ p md f σ) (requiresEvents Γ' p' md f' σ') := by
  refine rel₂_map (fun pre pre' hr => ?_) hp.requires_rel
  obtain ⟨hm, hfr, he⟩ := hr
  have hev := CExprRel.eval (hc.eraseRel he) hf hσ
  simp only [hfr, preconditionMd, hm, hp.name]
  split <;> exact ⟨hf, rfl, rfl, hev⟩

/-- The premise of a call that the unwrap's preconditions do not fail carries over to the related
procedure, at related factories and entry stores. -/
theorem unwrapOk_ren {p p' : Procedure} (hp : ProcRen p p') {n : ProcName}
    (hf : FacRen boxTy dynamicTy boxOp f f') (hσ : StoreRen boxTy dynamicTy f σ σ')
    (h : n = nullableValueName → ∀ pre ∈ p.requires, pre.free = false →
      Core.Expression.eval f σ (Sem.eraseExpr Γ pre.cond) ≠
        some (HasBool.ffVal (P := Core.Expression) f)) :
    n = nullableValueName → ∀ pre' ∈ p'.requires, pre'.free = false →
      Core.Expression.eval f' σ' (Sem.eraseExpr Γ' pre'.cond) ≠
        some (HasBool.ffVal (P := Core.Expression) f') := by
  intro hn pre' hm hfr he
  obtain ⟨pre, hpm, -, hfr', hr⟩ := rel₂_mem_right hp.requires_rel pre' hm
  refine h hn pre hpm (hfr'.symm.trans hfr) ?_
  change _ = some (SemValue.ofBool _ false) at he
  rw [hf.model.tc] at he
  exact (rel_ofBool_iff box_reserved.1 box_reserved.2
    (CExprRel.eval (hc.eraseRel hr) hf hσ) false).2 he

/-- **The assumed postcondition events of calls of related abstract procedures are related**,
at related entry and exit stores. -/
theorem assumeEnsuresEvents_ren {p p' : Procedure} (hp : ProcRen p p')
    (hf : FacRen boxTy dynamicTy boxOp f f') (hσ : StoreRen boxTy dynamicTy f σ σ')
    {h₀ h₀' : SemValue} (hh : ValRen boxTy dynamicTy f.model.tcInterp h₀ h₀')
    {σ₁ σ₁' : Store} (hσ₁ : StoreRen boxTy dynamicTy f σ₁ σ₁') :
    EvRel (assumeEnsuresEvents Γ p f σ h₀ σ₁) (assumeEnsuresEvents Γ' p' f' σ' h₀' σ₁') := by
  simp only [assumeEnsuresEvents, postEventsAt]
  refine rel₂_map (fun post post' hr => ?_) hp.ensures_rel
  obtain ⟨hl, hm, -, he⟩ := hr
  simp only [entryOld_congr hc.globalNames, hp.inputNames, hp.outputNames]
  exact ⟨hf, hl, congrArg MetaData.toCore hm, CExprRel.eval (hc.eraseRel he) hf
    (postStore_ren (entryOld_ren Γ _ _ hσ) ((StampsRen.init hσ hh).bind hσ₁))⟩

end CtxRen

/-! ## Constrained variables and the checks of procedures -/

section ProcChecks

variable (a b : String) (on : String → String) {Γ : UnorderedProgram}

/-- The parameters of a procedure after a signature map. -/
private theorem sigProc_params (p : Procedure) :
    (sigProc a b on p).inputs ++ (sigProc a b on p).outputs =
      (p.inputs ++ p.outputs).map fun (x, t) => (x, sigLTy a b t) := by
  simp [sigProc]

variable {a b} in
/-- The constrained variables of a procedure commute with signature maps. -/
theorem procVars_sig (hΓ : NamesFree a b Γ) {p : Procedure} (hp : ProcStable a b Γ p) :
    procVars (sigCtx a b on Γ) (sigProc a b on p) = procVars Γ p := by
  unfold procVars
  rw [sigProc_params, show (sigProc a b on p).body = p.body.map (sigBody a b on) from rfl,
    constrainedVars_sig on hΓ _ _ hp.params hp.inits]
  simp [sigProc, List.map_map, Function.comp_def]

variable {a b} in
/-- The entry checks of a procedure commute with signature maps. -/
theorem entryChecks_sig (hΓ : NamesFree a b Γ) (hbs : SigStable a b Γ) (hon : OpsKept on)
    {p : Procedure} (hp : ProcStable a b Γ p) :
    (entryChecks (sigCtx a b on Γ) (sigProc a b on p)).map resetCmd =
      (entryChecks Γ p).map (sigCmd a b on) := by
  unfold entryChecks
  rw [sigProc_params, show (sigProc a b on p).body = p.body.map (sigBody a b on) from rfl,
    constrainedVars_sig on hΓ _ _ hp.params hp.inits, List.map_flatMap, List.map_flatMap]
  simp only [sigProc, List.flatMap_map, checkVar_sig on hΓ hbs hon]

variable {a b} in
/-- The exit checks of a procedure commute with signature maps. -/
theorem exitChecks_sig (hΓ : NamesFree a b Γ) (hbs : SigStable a b Γ) (hon : OpsKept on)
    {p : Procedure} (hp : ProcStable a b Γ p) :
    (exitChecks (sigCtx a b on Γ) (sigProc a b on p)).map resetCmd =
      (exitChecks Γ p).map (sigCmd a b on) := by
  have hg := fun c => guardCheck_sig a b on (fun h => hΓ.reserved.1 (h ▸ by decide)) hon "$thrown" c
  unfold exitChecks
  rw [sigProc_params, show (sigProc a b on p).body = p.body.map (sigBody a b on) from rfl,
    constrainedVars_sig on hΓ _ _ hp.params hp.inits, List.map_flatMap, List.map_flatMap]
  simp only [sigProc, List.flatMap_map, List.map_map, List.any_map]
  simp only [Function.comp_def]
  split
  · congr 1
    funext xt
    have := congrArg (List.map (guardCheck "$thrown"))
      (checkVar_sig on hΓ hbs hon (constrainedVars Γ (p.inputs ++ p.outputs) p.body) true xt.1 p.md)
    simp only [List.map_map, Function.comp_def, resetCmd_guardCheck, hg] at this ⊢
    exact this
  · simp only [checkVar_sig on hΓ hbs hon]

end ProcChecks

/-- The constrained variables of parameters and a body have constrained types. -/
theorem constrainedVars_constrained (Γ : UnorderedProgram) (ps : List (Core.Expression.Ident × LTy))
    (bo : Option Body) : VarsConstrained Γ (constrainedVars Γ ps bo) := by
  have hadd : ∀ m x t, VarsConstrained Γ m → VarsConstrained Γ (addConstrainedVar Γ m x t) := by
    intro m x t hm q hq
    simp only [addConstrainedVar] at hq
    split at hq
    · rename_i n hn
      rcases List.mem_cons.1 hq with rfl | hq
      · simp only [constrainedName?, Option.filter_eq_some_iff, List.any_eq_true,
          beq_iff_eq] at hn
        obtain ⟨-, k, hk, hkn⟩ := hn
        exact ⟨k, hk, hkn⟩
      · exact hm q hq
    · exact hm q hq
  have hps : ∀ m, VarsConstrained Γ m → VarsConstrained Γ
      (ps.foldl (fun m (x, t) => addConstrainedVar Γ m x t) m) := by
    induction ps with
    | nil => exact fun m h => h
    | cons p ps ih => exact fun m h => ih _ (hadd _ _ _ h)
  have h0 : VarsConstrained Γ [] := nofun
  cases bo with
  | none => exact hps [] h0
  | some bd =>
    simp only [constrainedVars]
    have hm₀ := hps [] h0
    generalize ps.foldl (fun m (x, t) => addConstrainedVar Γ m x t) [] = m₀ at hm₀ ⊢
    generalize bd.cfg.blocks = bs
    induction bs generalizing m₀ with
    | nil => exact hm₀
    | cons lb bs ih =>
      simp only [List.foldl_cons]
      apply ih
      generalize lb.2.cmds = cs
      induction cs generalizing m₀ with
      | nil => exact hm₀
      | cons c cs ihc =>
        simp only [List.foldl_cons]
        apply ihc
        split
        · exact hadd _ _ _ hm₀
        · exact hm₀

/-- The constrained variables of a procedure whose writes its body checks have constrained
types. -/
theorem procVars_constrained (Γ : UnorderedProgram) (p : Procedure) :
    VarsConstrained Γ (procVars Γ p) := fun q hq =>
  constrainedVars_constrained Γ _ _ q (List.mem_filter.1 hq).1

namespace CtxRen

variable {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ')
include hc

/-- A procedure of the output related to one of the input has types with stable names
(`ProcStable`): they mention no `$Dynamic`. -/
theorem procStable {p p' : Procedure} (hp : ProcRen p p') : ProcStable boxTy dynamicTy Γ' p' where
  params xt hxt := hc.tyStable (hp.params xt hxt)
  inits bd hb lb hlb c hcm x t e md he :=
    hc.tyStable (((hp.body bd hb lb hlb).1 c hcm).2 t (by subst he; simp [cmdTys]))

/-- Related procedures have the same constrained variables. -/
theorem procVars {p p' : Procedure} (hp : ProcRen p p') :
    Sem.procVars Γ' p' = Sem.procVars Γ p := by
  rw [← procVars_sig boxOp hc.names (hc.procStable hp), hp.sig, hc.readBack,
    procVars_sig id hc.namesId (procStable_refl boxTy Γ p)]

/-- The entry checks of related procedures are related. -/
theorem entryChecks_rel {p p' : Procedure} (hp : ProcRen p p') :
    List.Rel₂ BaseRel (entryChecks Γ p) (entryChecks Γ' p') := by
  have e1 := entryChecks_sig boxOp hc.names hc.sigStable opsKept_boxOp (hc.procStable hp)
  have e2 := entryChecks_sig (a := boxTy) (b := boxTy) id hc.namesId (sigStable_refl boxTy Γ)
    ⟨rfl, rfl, rfl, rfl⟩ (procStable_refl boxTy Γ p)
  rw [hp.sig, hc.readBack, e2] at e1
  refine rel₂_of_map_eq e1.symm fun k hk => cmdDynFree_of ?_
  simp only [entryChecks, List.mem_flatMap] at hk
  obtain ⟨xt, -, hk⟩ := hk
  exact checkVar_dynFree hc.constraintsDyn hc.constrainedDyn _ _ _ _ k hk

/-- The exit checks of related procedures are related. -/
theorem exitChecks_rel {p p' : Procedure} (hp : ProcRen p p') :
    List.Rel₂ BaseRel (exitChecks Γ p) (exitChecks Γ' p') := by
  have e1 := exitChecks_sig boxOp hc.names hc.sigStable opsKept_boxOp (hc.procStable hp)
  have e2 := exitChecks_sig (a := boxTy) (b := boxTy) id hc.namesId (sigStable_refl boxTy Γ)
    ⟨rfl, rfl, rfl, rfl⟩ (procStable_refl boxTy Γ p)
  rw [hp.sig, hc.readBack, e2] at e1
  refine rel₂_of_map_eq e1.symm fun k hk => cmdDynFree_of ?_
  simp only [exitChecks, List.mem_flatMap, List.mem_map] at hk
  obtain ⟨xt, -, k₀, hk₀, rfl⟩ := hk
  have h₀ := checkVar_dynFree hc.constraintsDyn hc.constrainedDyn _ _ _ _ k₀ hk₀
  split
  · exact guardCheck_dynFree _ h₀
  · exact h₀

/-- **The frames of related bodies of related procedures are related.** -/
theorem procFrame_rel {p p' : Procedure} (hp : ProcRen p p') {b b' : Body} (hb : BodyRel b b') :
    FrRel Γ Γ' (procFrame Γ p b) (procFrame Γ' p' b') where
  body := hb
  throws := hp.throws
  vars := hc.procVars hp
  varsC := procVars_constrained Γ p
  varsC' := (hc.procVars hp ▸ procVars_constrained Γ' p' :)
  exits := hc.exitChecks_rel hp

end CtxRen

/-! ## Reads, writes and havocs of lists of variables -/

section Lists

variable (hf : FacRen boxTy dynamicTy boxOp f f')
include hf

omit hf in
/-- The empty stores are related. -/
theorem storeRen_empty : StoreRen boxTy dynamicTy f emptyStore emptyStore := fun _ => .none

/-- Reads of related stores read related values. -/
theorem readValues_ren (hσ : StoreRen boxTy dynamicTy f σ σ') {xs : List Core.Expression.Ident}
    {vs : List SemValue} (h : ReadValues f σ xs vs) :
    ∃ vs', ReadValues f' σ' xs vs' ∧
      List.Rel₂ (ValRen boxTy dynamicTy f.model.tcInterp) vs vs' := by
  induction h with
  | read_none => exact ⟨[], .read_none, .nil⟩
  | @read_some v xs vs x hx _ _ ih =>
    obtain ⟨vs', hr, hvs⟩ := ih
    rcases option_rel_cases (hσ x) with ⟨h1, -⟩ | ⟨w, v', h1, h2, hv⟩
    · rw [hx] at h1; cases h1
    rw [hx] at h1
    cases h1
    exact ⟨v' :: vs', .read_some h2 (hv.tc_eq'.trans hf.model.tc.symm) hr, .cons hv hvs⟩

omit hf in
/-- Initializations by related values in related stores give related stores. -/
theorem initStates_ren (hσ : StoreRen boxTy dynamicTy f σ σ') {xs : List Core.Expression.Ident}
    {vs vs' : List SemValue} (hvs : List.Rel₂ (ValRen boxTy dynamicTy f.model.tcInterp) vs vs')
    {σ₁ : Store} (h : InitStates σ xs vs σ₁) :
    ∃ σ₁', InitStates σ' xs vs' σ₁' ∧ StoreRen boxTy dynamicTy f σ₁ σ₁' := by
  induction h generalizing σ' vs' with
  | init_none => cases hvs; exact ⟨σ', .init_none, hσ⟩
  | init_some hi _ ih =>
    cases hvs with
    | cons hv hvs =>
      obtain ⟨σ₂', hi', hσ₂⟩ := initState_ren hσ hv hi
      obtain ⟨σ₁', hr, hσ₁⟩ := ih hσ₂ hvs
      exact ⟨σ₁', .init_some hi' hr, hσ₁⟩

omit hf in
/-- Updates by related values in related stores give related stores. -/
theorem updateStates_ren (hσ : StoreRen boxTy dynamicTy f σ σ') {xs : List Core.Expression.Ident}
    {vs vs' : List SemValue} (hvs : List.Rel₂ (ValRen boxTy dynamicTy f.model.tcInterp) vs vs')
    {σ₁ : Store} (h : UpdateStates σ xs vs σ₁) :
    ∃ σ₁', UpdateStates σ' xs vs' σ₁' ∧ StoreRen boxTy dynamicTy f σ₁ σ₁' := by
  induction h generalizing σ' vs' with
  | update_none => cases hvs; exact ⟨σ', .update_none, hσ⟩
  | update_some hu _ ih =>
    cases hvs with
    | cons hv hvs =>
      obtain ⟨σ₂', hu', hσ₂⟩ := updateState_ren hσ hv hu
      obtain ⟨σ₁', hr, hσ₁⟩ := ih hσ₂ hvs
      exact ⟨σ₁', .update_some hu' hr, hσ₁⟩

/-- Havocs in related stores have related havocs. -/
theorem havocVars_ren (hσ : StoreRen boxTy dynamicTy f σ σ') {xs : List Core.Expression.Ident}
    {σ₁ : Store} (h : Calls.HavocVars (P := Core.Expression) f σ xs σ₁) :
    ∃ σ₁', Calls.HavocVars (P := Core.Expression) f' σ' xs σ₁' ∧
      StoreRen boxTy dynamicTy f σ₁ σ₁' := by
  induction h generalizing σ' with
  | update_none => exact ⟨σ', .update_none, hσ⟩
  | @update_some σ₀ x v σ₂ f₀ xs' σ₃ hu hst _ ih =>
    obtain ⟨w, hw, -, hvt, hws⟩ := valueOfStoredTy_iff.1 hst
    rcases option_rel_cases (hσ x) with ⟨h1, -⟩ | ⟨w₁, w', h1, -, hw'⟩
    · rw [hw] at h1; cases h1
    rw [hw] at h1
    cases h1
    obtain ⟨v', hv, -⟩ := valRen_exists_right box_reserved.1 hvt hw'.hasCon
      (hw'.sort.symm.trans hws)
    obtain ⟨σ₂', hu', hσ₂⟩ := updateState_ren hσ hv hu
    obtain ⟨σ₁', hr, hσ₁⟩ := ih hf hσ₂
    exact ⟨σ₁', .update_some hu' ((valueOfStoredTy_ren hf hσ hv).1 hst) hr, hσ₁⟩

/-- Related evaluated expressions in related stores give related values. -/
theorem evalExpressions_ren (hσ : StoreRen boxTy dynamicTy f σ σ') {es es' : List CExpr}
    (hes : List.Rel₂ CExprRel es es') {vs : List SemValue}
    (h : EvalExpressions (P := Core.Expression) f σ es vs) :
    ∃ vs', EvalExpressions (P := Core.Expression) f' σ' es' vs' ∧
      List.Rel₂ (ValRen boxTy dynamicTy f.model.tcInterp) vs vs' := by
  induction h generalizing es' with
  | eval_none => cases hes; exact ⟨[], .eval_none, .nil⟩
  | @eval_some e σ₀ f₀ v es₀ vs₀ hd he _ ih =>
    cases hes with
    | @cons _ e' _ es₀' hr hes =>
      obtain ⟨vs', hev, hvs⟩ := ih hf hσ hes
      rcases option_rel_cases (hr.eval hf hσ) with ⟨h1, -⟩ | ⟨w, v', h1, h2, hv⟩
      · rw [he] at h1; cases h1
      rw [he] at h1
      cases h1
      have hfv : HasFvars.getFvars (P := Core.Expression) e' =
          HasFvars.getFvars (P := Core.Expression) e := by
        rw [← getFvars_sigCExpr boxTy dynamicTy boxOp e', hr.1, getFvars_sigCExpr]
      refine ⟨v' :: vs', .eval_some (fun x hx => ?_) h2 hev, .cons hv hvs⟩
      rw [hfv] at hx
      rcases option_rel_cases (hσ x) with ⟨h3, -⟩ | ⟨u, u', -, h4, -⟩
      · have := hd x hx; rw [h3] at this; cases this
      · rw [h4]; rfl

/-- A store of safe references is related to a store of safe references in a related heap. -/
theorem storeSafe_ren (hσ : StoreRen boxTy dynamicTy f σ σ') {h h' : SemValue}
    (hh : ValRen boxTy dynamicTy f.model.tcInterp h h') (hs : StoreSafe f h σ) :
    StoreSafe f' h' σ' := by
  intro x v' hx
  rcases option_rel_cases (hσ x) with ⟨-, h2⟩ | ⟨v, v₁, h1, h2, hv⟩
  · rw [hx] at h2; cases h2
  rw [hx] at h2
  cases h2
  exact (safeRef_ren hf hh hv).1 (hs x v h1)

/-- Related values each of the type stored at its target have related values of the related
stored types. -/
theorem storedTys_ren (hσ : StoreRen boxTy dynamicTy f σ σ') {xs : List Core.Expression.Ident}
    {vs vs' : List SemValue} (hvs : List.Rel₂ (ValRen boxTy dynamicTy f.model.tcInterp) vs vs')
    (h : List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) f σ) xs vs) :
    List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) f' σ') xs vs' := by
  induction h generalizing vs' with
  | nil => cases hvs; exact .nil
  | cons hx _ ih =>
    cases hvs with
    | cons hv hvs => exact .cons ((valueOfStoredTy_ren hf hσ hv).1 hx) (ih hvs)

end Lists

/-! ## Calls -/

section CallShape

variable (a b : String) (on : String → String) (X : UnorderedProgram) (q : Procedure)

/-- The globals a contract reads are kept by a signature map. -/
theorem contractReads_sig (gs : List String) :
    (sigProc a b on q).contractReads gs = q.contractReads gs := by
  simp [Procedure.contractReads, sigProc, List.map_map, Function.comp_def, getFvars_sigExpr]

/-- The globals a call passes are kept by a signature map. -/
theorem callGlobals_sig : callGlobals (sigCtx a b on X) (sigProc a b on q) = callGlobals X q := by
  unfold callGlobals contractGlobals
  rw [contractReads_sig]
  have hm : (sigProc a b on q).modifiesOf = q.modifiesOf := rfl
  have hb : (sigProc a b on q).body.isNone = q.body.isNone := by simp [sigProc]
  have hd : (sigProc a b on q).modifies = q.modifies := rfl
  rw [hm, hb, hd]
  split <;> simp [sigCtx, List.filter_map, List.map_map, Function.comp_def]

/-- The globals a call of an abstract procedure may write are kept by a signature map. -/
theorem writtenGlobals_sig :
    (writtenGlobals (sigCtx a b on X) (sigProc a b on q)).map Prod.fst =
      (writtenGlobals X q).map Prod.fst := by
  simp [writtenGlobals, sigCtx, List.filter_map, List.map_map, Function.comp_def,
    Procedure.modifiesOf, sigProc]

/-- The outputs a call chooses are kept by a signature map. -/
theorem chosenOutputs_sig :
    (chosenOutputs (sigProc a b on q)).map Prod.fst = (chosenOutputs q).map Prod.fst := by
  simp [chosenOutputs, sigProc, List.filter_map, List.map_map, Function.comp_def, List.any_map]

/-- The targets of the outputs a call chooses are kept by a signature map. -/
theorem outOnlyLhs_sig (lhs : List Core.Expression.Ident) :
    outOnlyLhs (sigProc a b on q) lhs = outOnlyLhs q lhs := by
  simp [outOnlyLhs, sigProc, List.map_map, Function.comp_def, List.any_map]

end CallShape

namespace CtxRen

variable {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ') {p p' : Procedure} (hp : ProcRen p p')
include hc hp

/-- Calls of related procedures pass the same globals. -/
theorem callGlobals : Sem.callGlobals Γ' p' = Sem.callGlobals Γ p := by
  rw [← callGlobals_sig boxTy dynamicTy boxOp, hp.sig, hc.readBack, callGlobals_sig]

/-- Calls of related abstract procedures may write the same globals. -/
theorem writtenGlobals : (Sem.writtenGlobals Γ' p').map Prod.fst =
    (Sem.writtenGlobals Γ p).map Prod.fst := by
  rw [← writtenGlobals_sig boxTy dynamicTy boxOp, hp.sig, hc.readBack, writtenGlobals_sig]

omit hc in
/-- Calls of related procedures choose the same outputs. -/
theorem chosenOutputs :
    (Sem.chosenOutputs p').map Prod.fst = (Sem.chosenOutputs p).map Prod.fst := by
  rw [← chosenOutputs_sig boxTy dynamicTy boxOp, hp.sig, chosenOutputs_sig]

omit hc in
/-- Calls of related procedures choose the outputs of the same targets. -/
theorem outOnlyLhs (lhs : List Core.Expression.Ident) :
    Sem.outOnlyLhs p' lhs = Sem.outOnlyLhs p lhs := by
  rw [← outOnlyLhs_sig boxTy dynamicTy boxOp, hp.sig, outOnlyLhs_sig]

end CtxRen

namespace CtxRen

variable {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ') {p p' : Procedure} (hp : ProcRen p p')
  (hf : FacRen boxTy dynamicTy boxOp f f')
include hc hp hf

/-- **The callee's entry stores of calls of related procedures are related.** -/
theorem callFrame_ren (hσ : StoreRen boxTy dynamicTy f σ σ') {args args' : List Expr}
    (ha : List.Rel₂ ExprRel args args') {lhs : List Core.Expression.Ident} {σ₀ : Store}
    (h : CallFrame Γ f σ p args lhs σ₀) :
    ∃ σ₀', CallFrame Γ' f' σ' p' args' lhs σ₀' ∧ StoreRen boxTy dynamicTy f σ₀ σ₀' := by
  obtain ⟨gvals, ins, outs, σG, σI, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨gvals', h1', hg⟩ := readValues_ren hf hσ h1
  obtain ⟨σG', h2', hσG⟩ := initStates_ren storeRen_empty hg h2
  obtain ⟨ins', h3', hi⟩ := evalExpressions_ren hf hσ
    (rel₂_map (fun _ _ he => hc.eraseRel he) ha) h3
  obtain ⟨σI', h4', hσI⟩ := initStates_ren hσG hi h4
  obtain ⟨outs', h5', ho⟩ := readValues_ren hf hσ h5
  obtain ⟨σ₀', h6', hσ₀⟩ := initStates_ren hσI ho h6
  refine ⟨σ₀', ⟨gvals', ins', outs', σG', σI', ?_, ?_, h3', ?_, ?_, ?_⟩, hσ₀⟩
  · rw [hc.callGlobals hp]; exact h1'
  · rw [hc.callGlobals hp]; exact h2'
  · rw [hp.inputNames]; exact h4'
  · rw [CtxRen.outOnlyLhs hp]; exact h5'
  · rw [CtxRen.chosenOutputs hp]; exact h6'

/-- **The globals copied back by calls of related procedures are related.** -/
theorem globalsBack_ren (hσ : StoreRen boxTy dynamicTy f σ σ') {σE σE' : Store}
    (hE : StoreRen boxTy dynamicTy f σE σE') {σG : Store} (h : GlobalsBack Γ f p σ σE σG) :
    ∃ σG', GlobalsBack Γ' f' p' σ' σE' σG' ∧ StoreRen boxTy dynamicTy f σG σG' := by
  obtain ⟨gvals, h1, h2⟩ := h
  obtain ⟨gvals', h1', hg⟩ := readValues_ren hf hE h1
  obtain ⟨σG', h2', hσG⟩ := updateStates_ren hσ hg h2
  exact ⟨σG', ⟨gvals', hc.callGlobals hp ▸ h1', hc.callGlobals hp ▸ h2'⟩, hσG⟩

/-- **The havocs of calls of related abstract procedures are related.** -/
theorem havoc_ren (hσ : StoreRen boxTy dynamicTy f σ σ') {σ₁ : Store} (h : Havoc Γ f p σ σ₁) :
    ∃ σ₁', Havoc Γ' f' p' σ' σ₁' ∧ StoreRen boxTy dynamicTy f σ₁ σ₁' := by
  obtain ⟨σ₁', h', hσ₁⟩ := havocVars_ren hf hσ h
  refine ⟨σ₁', ?_, hσ₁⟩
  unfold Havoc
  rw [hc.writtenGlobals hp, hp.outputNames]
  exact h'

end CtxRen

/-- A procedure of the input has a related procedure of the output of its name. -/
theorem CtxRen.findProc {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ') {n : ProcName}
    {p : Procedure} (h : Γ.findProcedure? n = some p) :
    ∃ p', Γ'.findProcedure? n = some p' ∧ ProcRen p p' := by
  have hm := hc.findProcedure n
  rw [h] at hm
  cases h' : Γ'.findProcedure? n with
  | none => rw [h'] at hm; cases hm
  | some p' =>
    rw [h'] at hm
    obtain ⟨h1, h2, h3, h4⟩ := hc.procsDyn p' (List.mem_of_find?_eq_some h')
    exact ⟨p', rfl, Option.some.inj hm, h1, h2, h3, h4⟩

/-! ## The goals of the simulation -/

/-- The results of related bodies: both returned or both raised related exceptions, in related
states of the factory `F`. -/
@[expose] def ResRel (F : Fac) : RunResult → RunResult → Prop
  | .returned s, .returned s' => StRel s s' ∧ s.env.factory = F
  | .raised s v, .raised s' v' =>
    StRel s s' ∧ s.env.factory = F ∧ ValRen boxTy dynamicTy F.model.tcInterp v v'
  | _, _ => False

/-- A command of the input from `s` is simulated by every related command of the output from a
related state, to a related state, which records a related exception, and related events. -/
@[expose] def CmdGoal (Γ' : UnorderedProgram) (s : CState) (c : IRCmd) (s₁ : CState)
    (evs : Trace Core.Expression) : Prop :=
  ∀ s' c', StRel s s' → CmdRel c c' → ∃ s₁' evs', EvalIRCmd Γ' s' c' s₁' evs' ∧
    StRel s₁ s₁' ∧ EvRel evs evs'

/-- A call of the input from `s` is simulated by the call with related arguments of the output
from a related state, to a related state, which records a related exception, and related
events. -/
@[expose] def CallGoal (Γ' : UnorderedProgram) (s : CState) (lhs : List Core.Expression.Ident)
    (n : ProcName) (args : List Expr) (md : MD) (s₁ : CState) (evs : Trace Core.Expression) :
    Prop :=
  ∀ s' args', StRel s s' → List.Rel₂ ExprRel args args' → ∃ s₁' evs',
    CallProc Γ' s' lhs n args' md s₁' evs' ∧ StRel s₁ s₁' ∧ EvRel evs evs'

/-- A run of the body of a procedure of the input is simulated by a run of the body of every
related procedure of the output from a related state, to a related result and events. -/
@[expose] def BodyGoal (Γ' : UnorderedProgram) (p : Procedure) (s₀ : CState)
    (evs : Trace Core.Expression) (r : RunResult) : Prop :=
  ∀ p' s₀', ProcRen p p' → StRel s₀ s₀' → ∃ r' evs', RunBody Γ' p' s₀' evs' r' ∧
    ResRel s₀.env.factory r r' ∧ EvRel evs evs'

/-- The output's CFG `cfg'` is the input's `cfg`: the CFGs of related frames. -/
@[expose] def CFGRel (Γ Γ' : UnorderedProgram) (cfg cfg' : CFG Label IBlock) : Prop :=
  ∃ fr fr', cfg = fr.cfg Γ ∧ cfg' = fr'.cfg Γ' ∧ FrRel Γ Γ' fr fr'

/-- The output's configuration `c'` is the input's `c` of the factory `F`: the same label,
related CFGs, commands, jumps, states and exceptions. -/
@[expose] def CfgRel (Γ Γ' : UnorderedProgram) (F : Fac) : CConfig → CConfig → Prop
  | .atBlock cfg t s, .atBlock cfg' t' s' =>
    t' = t ∧ CFGRel Γ Γ' cfg cfg' ∧ StRel s s' ∧ s.env.factory = F
  | .inBlock cfg t cs tr s, .inBlock cfg' t' cs' tr' s' =>
    t' = t ∧ CFGRel Γ Γ' cfg cfg' ∧ List.Rel₂ CmdRel cs cs' ∧ TrRel tr tr' ∧ StRel s s' ∧
      s.env.factory = F
  | .returned s, .returned s' => StRel s s' ∧ s.env.factory = F
  | .raised s v, .raised s' v' =>
    StRel s s' ∧ s.env.factory = F ∧ ValRen boxTy dynamicTy F.model.tcInterp v v'
  | _, _ => False

/-- A run of the input from a configuration is simulated by a run of the output from every
related configuration, to a related configuration with related events. -/
@[expose] def CfgGoal (Γ Γ' : UnorderedProgram) (c : CConfig) (evs : Trace Core.Expression)
    (c₂ : CConfig) : Prop :=
  ∀ F c', CfgRel Γ Γ' F c c' → ∃ c₂' evs',
    ReflTransTrace (StepCortex Γ' (EvalIRCmd Γ')) c' evs' c₂' ∧
      EvRel evs evs' ∧ CfgRel Γ Γ' F c₂ c₂'

/-! ## The command cases -/

/-- An expression of a related command is related. -/
private theorem exprRel_of {e e' : Expr}
    (h : sigExpr boxTy dynamicTy boxOp e' = sigExpr boxTy boxTy id e)
    (hd : e'.hasCon dynamicTy = false) : ExprRel e e' := ⟨h, hd⟩

namespace CtxRen

variable {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ')
include hc

/-- A base command is simulated. -/
theorem cmdGoal_base {s s₁ : CState} {k : Cmd CortexExpression} {evs : Trace Core.Expression}
    (h1 : EvalCState s.env.factory s (eraseCmd Γ k) s₁ evs)
    (h2 : ∀ x v, s₁.env.store x = some v → s.env.store x ≠ some v →
      WriteSafe s.env.factory s.heap v) (hr : (eraseCmd Γ k).readsHeap = false)
    (hn : NoLocWrite k) (hrd : cmdHasRead k Γ.sfReads = false ∨ s.env.store heapIdent ≠ none) :
    CmdGoal Γ' s (.cmd k) s₁ evs := by
  intro s' c' hs hk
  exact hc.base_sim hs hk h1 h2 hr hn hrd

/-- A check that reads `$heap` is simulated. -/
theorem cmdGoal_check {s : CState} {k : Cmd CortexExpression} {σ : Store}
    {evs : Trace Core.Expression} (hr : (eraseCmd Γ k).readsHeap = true)
    (h1 : EvalCmdE Core.Expression s.env.factory (s.checkStore (heapStore s.env.store s.heap))
      (eraseCmd Γ k) σ evs) :
    CmdGoal Γ' s (.cmd k) s evs := by
  intro s' c' hs hk
  obtain ⟨evs', h, hev⟩ := hc.check_sim hs hk hr h1
  exact ⟨s', evs', h, hs, hev⟩

/-- A base command that reads a location that is not a variable is simulated. -/
theorem cmdGoal_baseHeap {s : CState} {k : Cmd CortexExpression} {σ₁ : Store}
    {evs : Trace Core.Expression} (hrd : cmdHasRead k Γ.sfReads = true)
    (hnone : s.env.store heapIdent = none)
    (h1 : EvalCmdE Core.Expression s.env.factory s.view (eraseCmd Γ k) σ₁ evs)
    (h2 : ∀ x v, σ₁ x = some v → s.view x ≠ some v → WriteSafe s.env.factory s.heap v)
    (hn : NoLocWrite k) (hr : (eraseCmd Γ k).readsHeap = false) :
    CmdGoal Γ' s (.cmd k) { s with env := { s.env with store := s.unview σ₁ } } evs := by
  intro s' c' hs hk
  exact hc.baseHeap_sim hs hk hrd hnone h1 h2 hn hr

/-- A write of a location that is not a variable is simulated. -/
theorem cmdGoal_setLoc {s s₁ : CState} {loc : Location} {rhs : ExprOrNondet CortexExpression}
    {md : MetaData CortexExpression} (hn : CortexExpression.toIdent? loc = none)
    (h : EvalCLoc Γ s.env.factory s (.set loc rhs md) s₁ []) :
    CmdGoal Γ' s (.cmd (.set loc rhs md)) s₁ [] := by
  intro s' c' hs hk
  obtain ⟨s₁', h', hs₁⟩ := hc.setLoc_sim hs hk hn h
  exact ⟨s₁', [], h', hs₁, .nil⟩

omit hc in
/-- The initializers of related allocations are related. -/
private theorem inits_rel : ∀ {l l' : List (FieldRef × Expr)},
    l'.map (fun (r, e) => (r, sigExpr boxTy dynamicTy boxOp e)) =
      l.map (fun (r, e) => (r, sigExpr boxTy boxTy id e)) →
    (∀ e ∈ l'.map Prod.snd, e.hasCon dynamicTy = false) →
    List.Rel₂ (fun p p' => p'.1 = p.1 ∧ ExprRel p.2 p'.2) l l'
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | (r, e) :: l, (r', e') :: l', h, hp => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    exact .cons ⟨h.1.1, h.1.2, hp e' (.head _)⟩ (inits_rel h.2 fun x hx => hp x (.tail _ hx))

/-- An allocation is simulated. -/
theorem cmdGoal_new {s : CState} {x : Core.Expression.Ident} {ty : TypeName}
    {inits : List (FieldRef × Expr)} {md : MD} {cd : CompositeDecl} {v h₁ h' : SemValue}
    {σ₁ : Store} (h1 : Γ.findComposite? ty = some cd) (h2 : NewObj s.env.factory s.heap ty v h₁)
    (h3 : NewWrites Γ s.env.factory s.env.store s.heap v inits (listedFields Γ ty inits) h₁ h')
    (h4 : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x v)
    (h5 : UpdateState Core.Expression s.env.store x v σ₁)
    (h6 : ObjConstrained Γ s.env.factory h' v) :
    CmdGoal Γ' s (.new x ty inits md)
      { s with env := { s.env with store := σ₁ }, heap := h' } [] := by
  intro s' c' hs hk
  cases c' with
  | new x' ty' is' md' =>
    obtain ⟨he, hd, -⟩ := hk
    simp only [sigIRCmd, mapCmd, IRCmd.new.injEq] at he
    obtain ⟨rfl, rfl, hi, rfl⟩ := he
    obtain ⟨s₁', h, hs₁⟩ := hc.new_sim hs
      (inits_rel hi fun e he => hd e (by simpa [LowerGlobals.cmdExprs] using he)) h1 h2 h3 h4 h5 h6
    exact ⟨s₁', [], h, hs₁, .nil⟩
  | _ => simp [CmdRel, sigIRCmd, mapCmd] at hk

omit hc in
/-- A snapshot is simulated by the same snapshot. -/
theorem cmdGoal_snapshot {s : CState} {l : String} {md : MD} :
    CmdGoal Γ' s (.snapshot l md) { s with times := s.times.record l s.env.store s.heap } [] := by
  intro s' c' hs hk
  cases c' with
  | snapshot l' md' =>
    obtain ⟨he, -, -⟩ := hk
    simp only [sigIRCmd, mapCmd, IRCmd.snapshot.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨_, [], .snapshot,
      ⟨hs.fac, hs.store, hs.heap, hs.tags, hs.exn, hs.times.record _ hs.store hs.heap⟩, .nil⟩
  | _ => simp [CmdRel, sigIRCmd, mapCmd] at hk

/-- A type test is simulated. -/
theorem cmdGoal_instanceOf {s : CState} {x : Core.Expression.Ident} {obj : Expr} {ty : LTy}
    {md : MD} {v : SemValue} {mty : LMonoTy} {b : Bool} {σ₁ : Store}
    (h1 : LTy.toMonoType? ty = some mty)
    (h2 : Sem.ceval Γ s.env.factory s.env.store obj = some v)
    (h3 : TypeTest Γ s.env.factory v mty b)
    (h4 : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x
      (SemValue.ofBool s.env.factory.model.tcInterp b))
    (h5 : UpdateState Core.Expression s.env.store x
      (SemValue.ofBool s.env.factory.model.tcInterp b) σ₁) :
    CmdGoal Γ' s (.instanceOf x obj ty md) { s with env := { s.env with store := σ₁ } } [] := by
  intro s' c' hs hk
  cases c' with
  | instanceOf x' o' ty' md' =>
    obtain ⟨he, hd, ht⟩ := hk
    simp only [sigIRCmd, mapCmd, IRCmd.instanceOf.injEq, sigLTy_box] at he
    obtain ⟨rfl, ho, hty, rfl⟩ := he
    obtain ⟨s₁', h, hs₁⟩ := hc.instanceOf_sim hs
      (exprRel_of ho (hd o' (by simp [LowerGlobals.cmdExprs]))) hty
      (ht ty' (by simp [cmdTys])) h1 h2 h3 h4 h5
    exact ⟨s₁', [], h, hs₁, .nil⟩
  | _ => simp [CmdRel, sigIRCmd, mapCmd] at hk

/-- An array allocation is simulated. -/
theorem cmdGoal_newArray {s : CState} {x : Core.Expression.Ident} {ety : LTy} {len : Expr}
    {md : MD} {t : LMonoTy} {n v h' : SemValue} {σ₁ : Store}
    (h1 : LTy.toMonoType? ety = some t) (h2 : arrayTy t ∈ arrayTys Γ)
    (h3 : ElemInhabited Γ s.env.factory t)
    (h4 : Sem.ceval Γ s.env.factory s.env.store len = some n) (h5 : IsOfTy s.env.factory n .int)
    (h6 : NewArr Γ s.env.factory s.heap t n v h')
    (h7 : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x v)
    (h8 : UpdateState Core.Expression s.env.store x v σ₁) :
    CmdGoal Γ' s (.newArray x ety len md) { s with env := { s.env with store := σ₁ }, heap := h' }
      (negLenEvents Γ s.env.factory n md) := by
  intro s' c' hs hk
  cases c' with
  | newArray x' ty' l' md' =>
    obtain ⟨he, hd, ht⟩ := hk
    simp only [sigIRCmd, mapCmd, IRCmd.newArray.injEq, sigLTy_box] at he
    obtain ⟨rfl, hty, hl, rfl⟩ := he
    obtain ⟨s₁', evs', h, hs₁, hev⟩ := hc.newArray_sim hs hty (ht ty' (by simp [cmdTys]))
      (exprRel_of hl (hd l' (by simp [LowerGlobals.cmdExprs]))) h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨s₁', evs', h, hs₁, hev⟩
  | _ => simp [CmdRel, sigIRCmd, mapCmd] at hk

/-- An element read is simulated. -/
theorem cmdGoal_readElem {s : CState} {x : Core.Expression.Ident} {arr idx : Expr} {ety : LTy}
    {md : MD} {a i w : SemValue} {t : LMonoTy} {σ₁ : Store}
    (h1 : Sem.ceval Γ s.env.factory s.env.store arr = some a)
    (h3 : apiHolds s.env.factory [("$h", s.heap), ("$o", a)]
      (allocatedT (apiVar "$h") (apiVar "$o")))
    (h4 : Sem.ceval Γ s.env.factory s.env.store idx = some i) (h5 : IsOfTy s.env.factory i .int)
    (h6 : LTy.toMonoType? ety = some t) (h7 : arrayTy t ∈ arrayTys Γ)
    (h8 : apiEval s.env.factory [("$h", s.heap), ("$o", a), ("$i", i)]
      (elemReadT (Sem.eraseMono Γ t)) = some w)
    (h9 : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x w)
    (h10 : UpdateState Core.Expression s.env.store x w σ₁) :
    CmdGoal Γ' s (.readElem x arr idx ety md) { s with env := { s.env with store := σ₁ } }
      (boundsEvents Γ s.env.factory s.env.store s.heap arr idx md) := by
  intro s' c' hs hk
  cases c' with
  | readElem x' a' i' ty' md' =>
    obtain ⟨he, hd, ht⟩ := hk
    simp only [sigIRCmd, mapCmd, IRCmd.readElem.injEq, sigLTy_box] at he
    obtain ⟨rfl, ha, hi, hty, rfl⟩ := he
    obtain ⟨s₁', evs', h, hs₁, hev⟩ := hc.readElem_sim hs
      (exprRel_of ha (hd a' (by simp [LowerGlobals.cmdExprs])))
      (exprRel_of hi (hd i' (by simp [LowerGlobals.cmdExprs]))) hty (ht ty' (by simp [cmdTys]))
      h1 h3 h4 h5 h6 h7 h8 h9 h10
    exact ⟨s₁', evs', h, hs₁, hev⟩
  | _ => simp [CmdRel, sigIRCmd, mapCmd] at hk

/-- An element write is simulated. -/
theorem cmdGoal_writeElem {s : CState} {arr idx rhs : Expr} {ety : LTy} {md : MD}
    {a i w h' : SemValue} {t : LMonoTy}
    (h1 : Sem.ceval Γ s.env.factory s.env.store arr = some a)
    (h3 : apiHolds s.env.factory [("$h", s.heap), ("$o", a)]
      (allocatedT (apiVar "$h") (apiVar "$o")))
    (h4 : Sem.ceval Γ s.env.factory s.env.store idx = some i) (h5 : IsOfTy s.env.factory i .int)
    (h6 : Sem.ceval Γ s.env.factory s.env.store rhs = some w) (h7 : SafeRef s.env.factory s.heap w)
    (h8 : LTy.toMonoType? ety = some t) (h9 : arrayTy t ∈ arrayTys Γ)
    (h10 : IsOfTy s.env.factory w (Sem.eraseMono Γ t))
    (h11 : apiEval s.env.factory [("$h", s.heap), ("$o", a), ("$i", i), ("$w", w)]
      (elemWriteT (Sem.eraseMono Γ t)) = some h') :
    CmdGoal Γ' s (.writeElem arr idx rhs ety md) { s with heap := h' }
      (boundsEvents Γ s.env.factory s.env.store s.heap arr idx md ++
        checkEvents Γ (checkOf Γ true (Cortex.mangle t) rhs md) s.env.factory
          (heapStore s.env.store s.heap)) := by
  intro s' c' hs hk
  cases c' with
  | writeElem a' i' e' ty' md' =>
    obtain ⟨he, hd, ht⟩ := hk
    simp only [sigIRCmd, mapCmd, IRCmd.writeElem.injEq, sigLTy_box] at he
    obtain ⟨ha, hi, hr, hty, rfl⟩ := he
    obtain ⟨s₁', evs', h, hs₁, hev⟩ := hc.writeElem_sim hs
      (exprRel_of ha (hd a' (by simp [LowerGlobals.cmdExprs])))
      (exprRel_of hi (hd i' (by simp [LowerGlobals.cmdExprs])))
      (exprRel_of hr (hd e' (by simp [LowerGlobals.cmdExprs]))) hty (ht ty' (by simp [cmdTys]))
      h1 h3 h4 h5 h6 h7 h8 h9 h10 h11
    exact ⟨s₁', evs', h, hs₁, hev⟩
  | _ => simp [CmdRel, sigIRCmd, mapCmd] at hk

/-- A read of an array's length is simulated. -/
theorem cmdGoal_arrayLength {s : CState} {x : Core.Expression.Ident} {arr : Expr} {md : MD}
    {a n : SemValue} {σ₁ : Store}
    (h1 : Sem.ceval Γ s.env.factory s.env.store arr = some a)
    (h3 : apiHolds s.env.factory [("$h", s.heap), ("$o", a)]
      (allocatedT (apiVar "$h") (apiVar "$o")))
    (h4 : apiEval s.env.factory [("$h", s.heap), ("$o", a)] lengthReadT = some n)
    (h5 : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x n)
    (h6 : UpdateState Core.Expression s.env.store x n σ₁) :
    CmdGoal Γ' s (.arrayLength x arr md) { s with env := { s.env with store := σ₁ } } [] := by
  intro s' c' hs hk
  cases c' with
  | arrayLength x' a' md' =>
    obtain ⟨he, hd, -⟩ := hk
    simp only [sigIRCmd, mapCmd, IRCmd.arrayLength.injEq] at he
    obtain ⟨rfl, ha, rfl⟩ := he
    obtain ⟨s₁', h, hs₁⟩ := hc.arrayLength_sim hs
      (exprRel_of ha (hd a' (by simp [LowerGlobals.cmdExprs]))) h1 h3 h4 h5 h6
    exact ⟨s₁', [], h, hs₁, .nil⟩
  | _ => simp [CmdRel, sigIRCmd, mapCmd] at hk

/-- A test of an array's component type is simulated. -/
theorem cmdGoal_instanceOfComponent {s : CState} {x : Core.Expression.Ident} {obj arr : Expr}
    {md : MD} {v a : SemValue} {b : Bool} {σ₁ : Store}
    (h1 : Sem.ceval Γ s.env.factory s.env.store obj = some v)
    (h2 : Sem.ceval Γ s.env.factory s.env.store arr = some a)
    (h3 : ComponentTest Γ s.env.factory v a b)
    (h4 : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x
      (SemValue.ofBool s.env.factory.model.tcInterp b))
    (h5 : UpdateState Core.Expression s.env.store x
      (SemValue.ofBool s.env.factory.model.tcInterp b) σ₁) :
    CmdGoal Γ' s (.instanceOfComponent x obj arr md) { s with env := { s.env with store := σ₁ } }
      [] := by
  intro s' c' hs hk
  cases c' with
  | instanceOfComponent x' o' a' md' =>
    obtain ⟨he, hd, -⟩ := hk
    simp only [sigIRCmd, mapCmd, IRCmd.instanceOfComponent.injEq] at he
    obtain ⟨rfl, ho, ha, rfl⟩ := he
    obtain ⟨s₁', h, hs₁⟩ := hc.instanceOfComponent_sim hs
      (exprRel_of ho (hd o' (by simp [LowerGlobals.cmdExprs])))
      (exprRel_of ha (hd a' (by simp [LowerGlobals.cmdExprs]))) h1 h2 h3 h4 h5
    exact ⟨s₁', [], h, hs₁, .nil⟩
  | _ => simp [CmdRel, sigIRCmd, mapCmd] at hk

/-- A throw is simulated. -/
theorem cmdGoal_throw {s : CState} {e : Expr} {md : MD} {v : SemValue}
    (h1 : Sem.ceval Γ s.env.factory s.env.store e = some v)
    (h2 : SafeRef s.env.factory s.heap v) :
    CmdGoal Γ' s (.throw e md) { s with exn := some v } [] := by
  intro s' c' hs hk
  cases c' with
  | throw e' md' =>
    obtain ⟨he, hd, -⟩ := hk
    simp only [sigIRCmd, mapCmd, IRCmd.throw.injEq] at he
    obtain ⟨he, rfl⟩ := he
    obtain ⟨s₁', h, hs₁⟩ := hc.throw_sim hs
      (exprRel_of he (hd e' (by simp [LowerGlobals.cmdExprs]))) h1 h2
    exact ⟨s₁', [], h, hs₁, .nil⟩
  | _ => simp [CmdRel, sigIRCmd, mapCmd] at hk

/-- The checks before calls with related arguments are related. -/
theorem callPreChecks_rel (q : ProcName) {args args' : List Expr}
    (ha : List.Rel₂ ExprRel args args') (md : MD) :
    List.Rel₂ BaseRel (callPreChecks Γ q args md) (callPreChecks Γ' q args' md) := by
  have hm : args'.map (sigExpr boxTy dynamicTy boxOp) = args.map (sigExpr boxTy boxTy id) := by
    clear hc
    induction ha with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons, h.1, ih]
  have e1 := callPreChecks_sig boxOp hc.names hc.sigStable opsKept_boxOp q args' md
  have e2 := callPreChecks_sig (a := boxTy) (b := boxTy) id hc.namesId (sigStable_refl boxTy Γ)
    ⟨rfl, rfl, rfl, rfl⟩ q args md
  rw [hm, hc.readBack, e2] at e1
  have hd : ∀ e ∈ args', e.hasCon dynamicTy = false := by
    clear hc hm e1 e2
    induction ha with
    | nil => nofun
    | cons h _ ih =>
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact h.2
      · exact ih e he
  exact rel₂_of_map_eq e1.symm fun k hk =>
    cmdDynFree_of (callPreChecks_dynFree hc.constraintsDyn hc.constrainedDyn q hd md k hk)

omit hc in
/-- The arguments of related calls are related. -/
private theorem args_rel {args args' : List Expr}
    (h : args'.map (sigExpr boxTy dynamicTy boxOp) = args.map (sigExpr boxTy boxTy id))
    (hd : ∀ e ∈ args', e.hasCon dynamicTy = false) : List.Rel₂ ExprRel args args' :=
  rel₂_of_map_eq h hd

omit hc in
/-- A call is simulated. -/
theorem cmdGoal_call {s s₁ : CState} {lhs : List Core.Expression.Ident} {n : ProcName}
    {args : List Expr} {md : MD} {evs : Trace Core.Expression}
    (ih : CallGoal Γ' s lhs n args md s₁ evs) : CmdGoal Γ' s (.call lhs n args md) s₁ evs := by
  intro s' c' hs hk
  cases c' with
  | call lhs' n' args' md' =>
    obtain ⟨he, hd, -⟩ := hk
    simp only [sigIRCmd, mapCmd, IRCmd.call.injEq] at he
    obtain ⟨rfl, rfl, ha, rfl⟩ := he
    obtain ⟨s₁', evs', h, hs₁, hev⟩ := ih s' args' hs
      (args_rel ha fun e he => hd e (by simpa [LowerGlobals.cmdExprs] using he))
    exact ⟨s₁', evs', .call h, hs₁, hev⟩
  | _ => simp [CmdRel, sigIRCmd, mapCmd] at hk

/-- A virtual call is simulated. -/
theorem cmdGoal_vcall {s s₁ : CState} {lhs : List Core.Expression.Ident} {owner : TypeName}
    {meth : String} {r : Expr} {rs : List Expr} {md : MD} {v : SemValue} {t : LMonoTy}
    {evs : Trace Core.Expression}
    (h1 : Sem.ceval Γ s.env.factory s.env.store r = some v)
    (h2 : Sem.semDynTy Γ s.env.factory v = some t)
    (ih : CallGoal Γ' s lhs (Γ.dispatch owner meth t) (r :: rs) md s₁ evs) :
    CmdGoal Γ' s (.virtualCall lhs owner meth (r :: rs) md) s₁
      (stateCheckEvents Γ (callPreChecks Γ (implName owner meth) (r :: rs) md) s ++ evs) := by
  intro s' c' hs hk
  cases c' with
  | virtualCall lhs' o' m' args' md' =>
    obtain ⟨he, hd, -⟩ := hk
    simp only [sigIRCmd, mapCmd, IRCmd.virtualCall.injEq] at he
    obtain ⟨rfl, rfl, rfl, ha, rfl⟩ := he
    have hargs := args_rel ha fun e he => hd e (by simpa [LowerGlobals.cmdExprs] using he)
    cases hargs with
    | cons hr hrs =>
      obtain ⟨v', hv', hv⟩ := hc.ceval_some hs hr h1
      rw [hc.semDynTy hs hv] at h2
      obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.1 h2
      obtain ⟨s₁', evs', h, hs₁, hev⟩ := ih s' _ hs (.cons hr hrs)
      rw [hc.dispatchTy (semDynTy_cases ht')] at h
      exact ⟨s₁', _, .virtualCall hv' ht' h, hs₁,
        EvRel.append (hc.stateCheckEvents_ren (hc.callPreChecks_rel _ (.cons hr hrs) _) hs) hev⟩
  | _ => simp [CmdRel, sigIRCmd, mapCmd] at hk

/-- A call of a procedure that returns normally is simulated. -/
theorem callGoal_normal {s : CState} {lhs : List Core.Expression.Ident} {n : ProcName}
    {args : List Expr} {md : MD} {p : Procedure} {σ₀ : Store} {evs : Trace Core.Expression}
    {sE : CState} {outs : List SemValue} {σG σ₁ : Store} (h1 : Γ.findProcedure? n = some p)
    (h2 : p.isAbstract = false) (h3 : CallFrame Γ s.env.factory s.env.store p args lhs σ₀)
    (h4 : StoreSafe s.env.factory s.heap σ₀)
    (hnu : n = nullableValueName → ∀ pre ∈ p.requires, pre.free = false →
      Core.Expression.eval s.env.factory (bindHeap σ₀ s.heap) (Sem.eraseExpr Γ pre.cond) ≠
        some (HasBool.ffVal (P := Core.Expression) s.env.factory)) (h5 : lhs.Nodup)
    (h6 : ReadValues s.env.factory sE.env.store (p.outputs.map Prod.fst) outs)
    (h7 : GlobalsBack Γ s.env.factory p s.env.store sE.env.store σG)
    (h8 : List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory σG) lhs outs)
    (h9 : UpdateStates σG lhs outs σ₁)
    (ih : BodyGoal Γ' p (CState.init ⟨σ₀, s.env.factory⟩ s.heap) evs (.returned sE)) :
    CallGoal Γ' s lhs n args md { s with env := { s.env with store := σ₁ }, heap := sE.heap }
      (requiresEvents Γ p md s.env.factory (bindHeap σ₀ s.heap) ++
        checkEvents Γ (entryChecks Γ p) s.env.factory (heapStore σ₀ s.heap) ++ evs ++
          ensuresEvents Γ p.ensures (p.inputs.map Prod.fst) (p.outputs.map Prod.fst) σ₀ sE) := by
  intro s' args' hs ha
  obtain ⟨p', hfp', hp⟩ := hc.findProc h1
  obtain ⟨σ₀', hcf', hσ₀⟩ := hc.callFrame_ren hp hs.fac hs.store ha h3
  obtain ⟨r', evs', hrun, hres, hev⟩ := ih p' (CState.init ⟨σ₀', s'.env.factory⟩ s'.heap) hp
    ⟨hs.fac, hσ₀, hs.heap, hs.tags, .none, .init hσ₀ hs.heap⟩
  rcases r' with sE' | ⟨sE', v'⟩
  · obtain ⟨hsE, hfE⟩ := hres
    simp only at hfE
    have hsE₀ := hsE.store
    have hhE := hsE.heap
    rw [hfE] at hsE₀ hhE
    obtain ⟨outs', h6', hout⟩ := readValues_ren hs.fac hsE₀ h6
    obtain ⟨σG', h7', hσG⟩ := hc.globalsBack_ren hp hs.fac hs.store hsE₀ h7
    obtain ⟨σ₁', h9', hσ₁⟩ := updateStates_ren hσG hout h9
    refine ⟨_, _, .normal hfp' (hp.isAbstract.trans h2) hcf'
      (storeSafe_ren hs.fac hσ₀ hs.heap h4) (hc.unwrapOk_ren hp hs.fac (storeRen_bindHeap hσ₀ hs.heap) hnu) hrun h5
      (hp.outputNames ▸ h6') h7'
      (storedTys_ren hs.fac hσG hout h8) h9', ⟨hs.fac, hσ₁, hhE, hs.tags, hs.exn, hs.times⟩, ?_⟩
    rw [hp.inputNames, hp.outputNames]
    exact EvRel.append (EvRel.append (EvRel.append (hc.requiresEvents_ren hp md hs.fac (storeRen_bindHeap hσ₀ hs.heap))
      (hc.checkEvents_ren (hc.entryChecks_rel hp) hs.fac (storeRen_heapStore hσ₀ hs.heap))) hev)
      (hc.ensuresEvents_ren hp.ensures_rel _ _ hσ₀ hsE hfE)
  · exact absurd hres id

/-- A call of a procedure that raises is simulated. -/
theorem callGoal_raised {s : CState} {lhs : List Core.Expression.Ident} {n : ProcName}
    {args : List Expr} {md : MD} {p : Procedure} {σ₀ : Store} {evs : Trace Core.Expression}
    {sE : CState} {v : SemValue} {σG : Store} (h1 : Γ.findProcedure? n = some p)
    (h2 : p.isAbstract = false) (h3 : CallFrame Γ s.env.factory s.env.store p args lhs σ₀)
    (h4 : StoreSafe s.env.factory s.heap σ₀)
    (hnu : n = nullableValueName → ∀ pre ∈ p.requires, pre.free = false →
      Core.Expression.eval s.env.factory (bindHeap σ₀ s.heap) (Sem.eraseExpr Γ pre.cond) ≠
        some (HasBool.ffVal (P := Core.Expression) s.env.factory)) (h5 : lhs.Nodup)
    (h7 : GlobalsBack Γ s.env.factory p s.env.store sE.env.store σG)
    (ih : BodyGoal Γ' p (CState.init ⟨σ₀, s.env.factory⟩ s.heap) evs (.raised sE v)) :
    CallGoal Γ' s lhs n args md
      { s with env := { s.env with store := σG }, heap := sE.heap, exn := some v }
      (requiresEvents Γ p md s.env.factory (bindHeap σ₀ s.heap) ++
        checkEvents Γ (entryChecks Γ p) s.env.factory (heapStore σ₀ s.heap) ++
        evs) := by
  intro s' args' hs ha
  obtain ⟨p', hfp', hp⟩ := hc.findProc h1
  obtain ⟨σ₀', hcf', hσ₀⟩ := hc.callFrame_ren hp hs.fac hs.store ha h3
  obtain ⟨r', evs', hrun, hres, hev⟩ := ih p' (CState.init ⟨σ₀', s'.env.factory⟩ s'.heap) hp
    ⟨hs.fac, hσ₀, hs.heap, hs.tags, .none, .init hσ₀ hs.heap⟩
  rcases r' with sE' | ⟨sE', v'⟩
  · exact absurd hres id
  · obtain ⟨⟨-, hsE, hhE⟩, hfE, hv⟩ := hres
    simp only at hfE
    rw [hfE] at hsE hhE
    obtain ⟨σG', h7', hσG⟩ := hc.globalsBack_ren hp hs.fac hs.store hsE h7
    refine ⟨_, _, .raised hfp' (hp.isAbstract.trans h2) hcf'
      (storeSafe_ren hs.fac hσ₀ hs.heap h4) (hc.unwrapOk_ren hp hs.fac (storeRen_bindHeap hσ₀ hs.heap) hnu) hrun h5 h7',
      ⟨hs.fac, hσG, hhE, hs.tags, .some hv, hs.times⟩, ?_⟩
    exact EvRel.append (EvRel.append (hc.requiresEvents_ren hp md hs.fac (storeRen_bindHeap hσ₀ hs.heap))
      (hc.checkEvents_ren (hc.entryChecks_rel hp) hs.fac (storeRen_heapStore hσ₀ hs.heap))) hev

/-- A call of an abstract procedure is simulated. -/
theorem callGoal_abstract {s : CState} {lhs : List Core.Expression.Ident} {n : ProcName}
    {args : List Expr} {md : MD} {p : Procedure} {σ₀ σ₁ : Store} {outs : List SemValue}
    {σG σ' : Store} {h' : SemValue} (h1 : Γ.findProcedure? n = some p)
    (h2 : p.isAbstract = true) (h3 : CallFrame Γ s.env.factory s.env.store p args lhs σ₀)
    (h4 : StoreSafe s.env.factory s.heap σ₀) (h5 : Havoc Γ s.env.factory p σ₀ σ₁)
    (h6 : IsOfTy s.env.factory h' heapTy) (h7 : CortexGrows Γ s.env.factory s.heap h')
    (h9 : StoreSafe s.env.factory h' σ₁) (h11 : lhs.Nodup)
    (h12 : ReadValues s.env.factory σ₁ (p.outputs.map Prod.fst) outs)
    (h13 : GlobalsBack Γ s.env.factory p s.env.store σ₁ σG)
    (h14 : List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory σG) lhs outs)
    (h15 : UpdateStates σG lhs outs σ') :
    CallGoal Γ' s lhs n args md { s with env := { s.env with store := σ' }, heap := h' }
      (requiresEvents Γ p md s.env.factory (bindHeap σ₀ s.heap) ++
        checkEvents Γ (entryChecks Γ p) s.env.factory (heapStore σ₀ s.heap) ++
        assumeEnsuresEvents Γ p s.env.factory σ₀ s.heap (bindHeap σ₁ h')) := by
  intro s' args' hs ha
  obtain ⟨h8, h7, h10, h16⟩ := h7
  have hab := box_reserved
  obtain ⟨p', hfp', hp⟩ := hc.findProc h1
  obtain ⟨σ₀', hcf', hσ₀⟩ := hc.callFrame_ren hp hs.fac hs.store ha h3
  obtain ⟨σ₁', h5', hσ₁⟩ := hc.havoc_ren hp hs.fac hσ₀ h5
  obtain ⟨h'', hh, h6'⟩ := isOfTy_exists_right hs.fac (t := heapTy) (by decide)
    (renCon_heapTy ▸ h6)
  obtain ⟨outs', h12', hout⟩ := readValues_ren hs.fac hσ₁ h12
  obtain ⟨σG', h13', hσG⟩ := hc.globalsBack_ren hp hs.fac hs.store hσ₁ h13
  obtain ⟨σ'', h15', hσ''⟩ := updateStates_ren hσG hout h15
  have h8' : ∀ o', IsOfTy s'.env.factory o' compositeTy →
      apiHolds s'.env.factory [("$h", s'.heap), ("$o", o')]
        (allocatedT (apiVar "$h") (apiVar "$o")) →
      apiHolds s'.env.factory [("$h", h''), ("$o", o')]
        (allocatedT (apiVar "$h") (apiVar "$o")) := by
    intro o' ho' ha'
    obtain ⟨o, ho, ho₀⟩ := isOfTy_exists_left hs.fac (t := compositeTy) (by decide) ho'
    rw [renCon_compositeTy] at ho₀
    have ha₀ := (apiHolds_ren hab hs.fac (.two "$h" "$o" hs.heap ho)
      (e := allocatedT (apiVar "$h") (apiVar "$o")) (by decide)).2 ha'
    simp only [renSig_allocatedT, renSig_apiVar] at ha₀
    have hb := h8 o ho₀ ha₀
    exact (apiHolds_ren hab hs.fac (.two "$h" "$o" hh ho)
      (e := allocatedT (apiVar "$h") (apiVar "$o")) (by decide)).1
      (by simpa [renSig_allocatedT, renSig_apiVar] using hb)
  refine ⟨_, _, .abstract hfp' (hp.isAbstract.trans h2) hcf'
    (storeSafe_ren hs.fac hσ₀ hs.heap h4) h5' h6'
    ⟨h8', wellTagged_ren hs.fac hc.compNames (fun c h => (hc.boxNames c h).1) hh h7,
      heapClosed_ren hs.fac (fun r d' hr => hc.findField' hr) hc.elemTys_rel hh h10,
      hc.heapConstrained_ren hs.fac hh h16.1, finiteAlloc_ren hs.fac hh h16.2⟩
    (storeSafe_ren hs.fac hσ₁ hh h9) h11
    (hp.outputNames ▸ h12') h13' (storedTys_ren hs.fac hσG hout h14) h15',
    ⟨hs.fac, hσ'', hh, hs.tags, hs.exn, hs.times⟩, ?_⟩
  exact EvRel.append (EvRel.append (hc.requiresEvents_ren hp md hs.fac (storeRen_bindHeap hσ₀ hs.heap))
    (hc.checkEvents_ren (hc.entryChecks_rel hp) hs.fac (storeRen_heapStore hσ₀ hs.heap)))
    (hc.assumeEnsuresEvents_ren hp hs.fac hσ₀ hs.heap (storeRen_bindHeap hσ₁ hh))

end CtxRen

/-! ## The configuration cases -/

/-- One step is a run. -/
private theorem step_one' {A E : Type _} {r : A → List E → A → Prop} {x y : A} {e : List E}
    (h : r x e y) : ReflTransTrace r x e y := by
  simpa using ReflTransTrace.step _ _ _ _ _ h (.refl _)

/-- A state related to one that records no exception records none. -/
private theorem StRel.exn_none {s s' : CState} (hs : StRel s s') (h : s.exn = none) :
    s'.exn = none := by
  rcases option_rel_cases hs.exn with ⟨-, h'⟩ | ⟨v, -, hv, -⟩
  · exact h'
  · rw [h] at hv; cases hv

/-- A state related to one that records an exception records a related exception. -/
private theorem StRel.exn_some {s s' : CState} (hs : StRel s s') {v : SemValue}
    (h : s.exn = some v) :
    ∃ v', s'.exn = some v' ∧ ValRen boxTy dynamicTy s.env.factory.model.tcInterp v v' := by
  rcases option_rel_cases hs.exn with ⟨h', -⟩ | ⟨w, v', hw, hv', hr⟩
  · rw [h] at h'; cases h'
  · rw [h] at hw; cases hw; exact ⟨v', hv', hr⟩

namespace CtxRen

variable {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ')

omit hc in
/-- An empty run is simulated. -/
theorem cfgGoal_refl (c : CConfig) : CfgGoal Γ Γ' c [] c :=
  fun _ c' h => ⟨c', [], .refl _, .nil, h⟩

omit hc in
/-- A simulated step followed by a simulated run is simulated. -/
theorem cfgGoal_trans {c c₁ c₂ : CConfig} {e e' : Trace Core.Expression}
    (h : CfgGoal Γ Γ' c e c₁) (h' : CfgGoal Γ Γ' c₁ e' c₂) : CfgGoal Γ Γ' c (e ++ e') c₂ := by
  intro F c' hrel
  obtain ⟨c₁', e₁, hr₁, ht₁, hc₁⟩ := h F c' hrel
  obtain ⟨c₂', e₂, hr₂, ht₂, hc₂⟩ := h' F c₁' hc₁
  exact ⟨c₂', e₁ ++ e₂, .trans _ hr₁ hr₂, ht₁.append ht₂, hc₂⟩

include hc

/-- A run of a body that returns is simulated. -/
theorem bodyGoal_returned {p : Procedure} {b : Body} {s₀ sE : CState}
    {evs : Trace Core.Expression} (hb : p.body = some b)
    (ih : CfgGoal Γ Γ' (.atBlock ((procFrame Γ p b).cfg Γ) b.cfg.entry s₀) evs
      (.returned sE)) :
    BodyGoal Γ' p s₀ evs (.returned sE) := by
  intro p' s₀' hp hs₀
  obtain ⟨b', hb', hbr⟩ := hp.body_some hb
  obtain ⟨c₂', evs', htr, hev, hc₂⟩ := ih s₀.env.factory
    (.atBlock ((procFrame Γ' p' b').cfg Γ') b'.cfg.entry s₀')
    ⟨hbr.entry, ⟨_, _, rfl, rfl, hc.procFrame_rel hp hbr⟩, hs₀, rfl⟩
  rcases c₂' with _ | _ | sE' | _ <;> try exact absurd hc₂ id
  exact ⟨.returned sE', evs', .returned hb' htr, hc₂, hev⟩

/-- A run of a body that raises is simulated. -/
theorem bodyGoal_raised {p : Procedure} {b : Body} {s₀ sE : CState} {v : SemValue}
    {evs : Trace Core.Expression} (hb : p.body = some b)
    (ih : CfgGoal Γ Γ' (.atBlock ((procFrame Γ p b).cfg Γ) b.cfg.entry s₀) evs
      (.raised sE v)) :
    BodyGoal Γ' p s₀ evs (.raised sE v) := by
  intro p' s₀' hp hs₀
  obtain ⟨b', hb', hbr⟩ := hp.body_some hb
  obtain ⟨c₂', evs', htr, hev, hc₂⟩ := ih s₀.env.factory
    (.atBlock ((procFrame Γ' p' b').cfg Γ') b'.cfg.entry s₀')
    ⟨hbr.entry, ⟨_, _, rfl, rfl, hc.procFrame_rel hp hbr⟩, hs₀, rfl⟩
  rcases c₂' with _ | _ | _ | ⟨sE', v'⟩ <;> try exact absurd hc₂ id
  exact ⟨.raised sE' v', evs', .raised hb' htr, hc₂, hev⟩

/-- A fetch, in a state that records no exception, is simulated. -/
theorem fetch_goal {cfg : CFG Label IBlock} {t : Label} {s : CState} {blk : IBlock}
    (hl : cfg.blocks.lookup t = some blk) (hs₀ : s.exn = none) :
    CfgGoal Γ Γ' (.atBlock cfg t s) [] (.inBlock cfg t blk.cmds blk.transfer s) := by
  intro F c' hrel
  rcases c' with ⟨cfg', t', s'⟩ | _ | _ | _ <;> try exact absurd hrel id
  obtain ⟨rfl, ⟨fr, fr', rfl, rfl, hfr⟩, hs, hF⟩ := hrel
  obtain ⟨b, hb, rfl⟩ := lookup_frCfg.1 hl
  obtain ⟨b', hb', hbr⟩ := hfr.body.lookup hb
  exact ⟨_, [], step_one' (stepFetch (lookup_frCfg.2 ⟨b', hb', rfl⟩) (hs.exn_none hs₀)), .nil,
    rfl, ⟨fr, fr', rfl, rfl, hfr⟩, hc.blockCmds_rel hfr hbr, hbr.2, hs, hF⟩

omit hc in
/-- A command step in a block, between states that record no exception, is simulated. -/
theorem stepCmd_goal {cfg : CFG Label IBlock} {t : Label} {c : IRCmd} {cs : List IRCmd}
    {tr : TransferCmd Label CortexExpression} {s r : CState} {evs : Trace Core.Expression}
    (h : EvalIRCmd Γ s c r evs) (hs₀ : s.exn = none) (hr₀ : r.exn = none)
    (ih : CmdGoal Γ' s c r evs) :
    CfgGoal Γ Γ' (.inBlock cfg t (c :: cs) tr s) evs (.inBlock cfg t cs tr r) := by
  intro F c' hrel
  rcases c' with _ | ⟨cfg', t', cs', tr', s'⟩ | _ | _ <;> try exact absurd hrel id
  obtain ⟨rfl, hcfg, hcs, htr, hs, hF⟩ := hrel
  cases hcs with
  | cons hcc hcs =>
    rename_i c' cs'
    obtain ⟨r', evs', h', hr, hev⟩ := ih s' c' hs hcc
    have hs' := hs.exn_none hs₀
    exact ⟨_, evs', step_one' (stepCmd h' ((hr.exn_none hr₀).trans hs'.symm) hs'), hev, rfl,
      hcfg, hcs, htr, hr, (EvalIRCmd.factory_eq h).trans hF⟩

/-- A jump on a condition, in a state that records no exception, is simulated. -/
theorem goto_goal {cfg : CFG Label IBlock} {t : Label} {c : Expr} {lt lf : Label} {md : MD}
    {s : CState} (x : Bool) (hcond : Sem.ceval Γ s.env.factory s.env.store c =
      some (SemValue.ofBool s.env.factory.model.tcInterp x)) (hs₀ : s.exn = none) :
    CfgGoal Γ Γ' (.inBlock cfg t [] (.condGoto c lt lf md) s) []
      (.atBlock cfg (if x then lt else lf) s) := by
  intro F c' hrel
  rcases c' with _ | ⟨cfg', t', cs', tr', s'⟩ | _ | _ <;> try exact absurd hrel id
  obtain ⟨rfl, hcfg, hcs, ⟨htr, htd⟩, hs, hF⟩ := hrel
  cases hcs
  cases tr' with
  | condGoto c' lt' lf' md' => ?_
  | finish _ => simp at htr
  | nondetGoto _ _ _ => simp at htr
  simp only [TransferCmd.mapGuard_condGoto, TransferCmd.condGoto.injEq] at htr
  obtain ⟨hce, rfl, rfl, rfl⟩ := htr
  have he : ExprRel c c' := ⟨hce, htd c' (by simp [TransferCmd.guards])⟩
  have hcond' := (rel_ofBool_iff box_reserved.1 box_reserved.2 (hc.ceval hs.fac hs.store he) x).1
    hcond
  rw [← hs.fac.model.tc] at hcond'
  exact ⟨_, [], step_one' (stepGoto hcond' (hs.exn_none hs₀)), .nil, rfl, hcfg, hs, hF⟩

omit hc in
/-- A nondeterministic jump, in a state that records no exception, is simulated. -/
theorem nondet_goal {cfg : CFG Label IBlock} {t lt lf : Label} {md : MD} {s : CState} (b : Bool)
    (hs₀ : s.exn = none) :
    CfgGoal Γ Γ' (.inBlock cfg t [] (.nondetGoto lt lf md) s) []
      (.atBlock cfg (if b then lt else lf) s) := by
  intro F c' hrel
  rcases c' with _ | ⟨cfg', t', cs', tr', s'⟩ | _ | _ <;> try exact absurd hrel id
  obtain ⟨rfl, hcfg, hcs, ⟨htr, -⟩, hs, hF⟩ := hrel
  cases hcs
  cases tr' with
  | condGoto _ _ _ _ => simp at htr
  | finish _ => simp at htr
  | nondetGoto lt' lf' md' => ?_
  simp only [TransferCmd.mapGuard_nondetGoto, TransferCmd.goto.injEq, true_and] at htr
  obtain ⟨rfl, rfl, rfl⟩ := htr
  exact ⟨_, [], step_one' (stepNondet b (hs.exn_none hs₀)), .nil, rfl, hcfg, hs, hF⟩

omit hc in
/-- A `finish`, in a state that records no exception, is simulated. -/
theorem finish_goal {cfg : CFG Label IBlock} {t : Label} {md : MD} {s : CState}
    (hs₀ : s.exn = none) : CfgGoal Γ Γ' (.inBlock cfg t [] (.finish md) s) [] (.returned s) := by
  intro F c' hrel
  rcases c' with _ | ⟨cfg', t', cs', tr', s'⟩ | _ | _ <;> try exact absurd hrel id
  obtain ⟨rfl, -, hcs, ⟨htr, -⟩, hs, hF⟩ := hrel
  cases hcs
  cases tr' <;> simp at htr
  exact ⟨_, [], step_one' (stepFinish (hs.exn_none hs₀)), .nil, hs, hF⟩

omit hc in
/-- A signature map keeps the metadata of a command. -/
theorem md_sig (a b : String) (on : String → String) (c : IRCmd) :
    Sem.IRCmd.md (sigIRCmd a b on c) = Sem.IRCmd.md c := by
  cases c with
  | cmd k => rcases k with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rfl
  | _ => rfl

omit hc in
/-- A signature map keeps the summary of an uncaught exception. -/
theorem raiseSummary_sig (a b : String) (on : String → String) (X : UnorderedProgram) (c : IRCmd) :
    raiseSummary (sigCtx a b on X) (sigIRCmd a b on c) = raiseSummary X c := by
  have hs : ∀ q, raiseSummary.callSummary (sigCtx a b on X) q = raiseSummary.callSummary X q := by
    intro q
    simp only [raiseSummary.callSummary, findProcedure_sig, Option.bind_map]
    rfl
  cases c with
  | cmd k => rcases k with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rfl
  | _ => simp [raiseSummary, sigIRCmd, mapCmd, hs]

/-- The dynamic type of an exception of the input is that of the related exception of the
output, with `$Box` and `$Dynamic` exchanged, a class or an array type. -/
private theorem exnTy {s s' : CState} (hs : StRel s s') {v v' : SemValue}
    (hv : ValRen boxTy dynamicTy s.env.factory.model.tcInterp v v') {ty : LMonoTy}
    (hdt : Sem.semDynTy Γ s.env.factory v = some ty) :
    ∃ ty', Sem.semDynTy Γ' s'.env.factory v' = some ty' ∧ ty = boxSwapTy ty' ∧
      ((∃ c ∈ Γ'.composites, ty' = tcon c.name) ∨ ∃ t, ty' = arrayTy t) := by
  rw [hc.semDynTy hs hv] at hdt
  obtain ⟨ty', hty', rfl⟩ := Option.map_eq_some_iff.1 hdt
  exact ⟨ty', hty', rfl, semDynTy_cases hty'⟩

/-- Of related CFGs, the output's has a block at the label of each block of the input's, with the
same `throws` clause, whose handler of an exception of a class or an array type is the input's
block's handler of that type with `$Box` and `$Dynamic` exchanged. -/
private theorem lookup_exn {cfg cfg' : CFG Label IBlock} (hcfg : CFGRel Γ Γ' cfg cfg')
    {t : Label} {blk : IBlock} (hl : cfg.blocks.lookup t = some blk) :
    ∃ blk', cfg'.blocks.lookup t = some blk' ∧ blk'.throws = blk.throws ∧
      ∀ ty', ((∃ c ∈ Γ'.composites, ty' = tcon c.name) ∨ ∃ t, ty' = arrayTy t) →
        blk'.handlerFor? Γ' ty' = blk.handlerFor? Γ (boxSwapTy ty') := by
  obtain ⟨fr, fr', rfl, rfl, hfr⟩ := hcfg
  obtain ⟨b, hb, rfl⟩ := lookup_frCfg.1 hl
  obtain ⟨b', hb', -⟩ := hfr.body.lookup hb
  refine ⟨_, lookup_frCfg.2 ⟨b', hb', rfl⟩, hfr.throws, fun ty' hd => ?_⟩
  rw [frCfg_handlerFor, frCfg_handlerFor, hc.handlerTy hd]
  simp only [Body.handlerFor?, hfr.body.handlers]

/-- A caught exception is simulated. -/
theorem caught_goal {cfg : CFG Label IBlock} {t : Label} {c : IRCmd} {cs : List IRCmd}
    {tr : TransferCmd Label CortexExpression} {s s₁ : CState} {v : SemValue}
    {evs : Trace Core.Expression} {ty : LMonoTy} {h : Handler} {blk : IBlock}
    (hcmd : EvalIRCmd Γ s c s₁ evs) (hx : s₁.exn = some v)
    (hdt : Sem.semDynTy Γ s.env.factory v = some ty) (hl : cfg.blocks.lookup t = some blk)
    (hh : blk.handlerFor? Γ ty = some h)
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s₁.env.factory s₁.env.store h.binder v)
    (ih : CmdGoal Γ' s c s₁ evs) :
    CfgGoal Γ Γ' (.inBlock cfg t (c :: cs) tr s) evs
      (.atBlock cfg h.target
        ⟨{ s₁.env with store := s₁.env.store.update h.binder v }, s₁.heap, none, s₁.times⟩) := by
  intro F c' hrel
  rcases c' with _ | ⟨cfg', t', cs', tr', s'⟩ | _ | _ <;> try exact absurd hrel id
  obtain ⟨rfl, hcfg, hcs, htr, hs, hF⟩ := hrel
  cases hcs with
  | cons hcc hcs =>
    rename_i c' cs'
    obtain ⟨s₁', evs', h', hs₁, hev⟩ := ih s' c' hs hcc
    have hfe := EvalIRCmd.factory_eq hcmd
    obtain ⟨v', hx', hv⟩ := hs₁.exn_some hx
    obtain ⟨ty', hty', rfl, hd⟩ := hc.exnTy hs₁ hv (hfe ▸ hdt)
    obtain ⟨blk', hl', -, hh'⟩ := hc.lookup_exn hcfg hl
    refine ⟨_, evs', step_one' (.cmd_caught h' hx' ((EvalIRCmd.factory_eq h') ▸ hty') hl'
      ((hh' ty' hd).trans hh) ((valueOfStoredTy_ren hs₁.fac hs₁.store hv).1 hst)), hev, rfl, hcfg,
      ⟨hs₁.fac, hs₁.store.update _ hv, hs₁.heap, hs₁.tags, .none, hs₁.times⟩, hfe.trans hF⟩

/-- An exception that escapes a procedure with `throws` is simulated. -/
theorem throws_goal {cfg : CFG Label IBlock} {t : Label} {c : IRCmd} {cs : List IRCmd}
    {tr : TransferCmd Label CortexExpression} {s s₁ : CState} {v : SemValue}
    {evs : Trace Core.Expression} {ty : LMonoTy} {th : TypeName} {blk : IBlock}
    (hcmd : EvalIRCmd Γ s c s₁ evs) (hx : s₁.exn = some v)
    (hdt : Sem.semDynTy Γ s.env.factory v = some ty) (hl : cfg.blocks.lookup t = some blk)
    (hh : blk.handlerFor? Γ ty = none) (hth : blk.throws = some th)
    (ih : CmdGoal Γ' s c s₁ evs) :
    CfgGoal Γ Γ' (.inBlock cfg t (c :: cs) tr s) evs (.raised s₁ v) := by
  intro F c' hrel
  rcases c' with _ | ⟨cfg', t', cs', tr', s'⟩ | _ | _ <;> try exact absurd hrel id
  obtain ⟨rfl, hcfg, hcs, htr, hs, hF⟩ := hrel
  cases hcs with
  | cons hcc hcs =>
    rename_i c' cs'
    obtain ⟨s₁', evs', h', hs₁, hev⟩ := ih s' c' hs hcc
    have hfe := EvalIRCmd.factory_eq hcmd
    obtain ⟨v', hx', hv⟩ := hs₁.exn_some hx
    obtain ⟨ty', hty', rfl, hd⟩ := hc.exnTy hs₁ hv (hfe ▸ hdt)
    obtain ⟨blk', hl', hth', hh'⟩ := hc.lookup_exn hcfg hl
    exact ⟨_, evs', step_one' (.cmd_uncaught_throws h' hx' ((EvalIRCmd.factory_eq h') ▸ hty') hl'
      ((hh' ty' hd).trans hh) (hth'.trans hth)), hev, hs₁, hfe.trans hF, hfe.trans hF ▸ hv⟩

omit hc in
/-- The events of an exception escaping a procedure without `throws` from related commands are
related, in related factories and stores. -/
theorem uncaughtEvents_ren {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f') {σ σ' : Store}
    (hσ : StoreRen boxTy dynamicTy f σ σ') {c c' : IRCmd}
    (hmd : Sem.IRCmd.md c' = Sem.IRCmd.md c)
    (hsum : raiseSummary Γ' c' = raiseSummary Γ c) :
    EvRel (uncaughtEvents Γ f σ c) (uncaughtEvents Γ' f' σ' c') := by
  have he := CExprRel.eval (e := .const Core.valueLoc (.boolConst false))
    (e' := .const Core.valueLoc (.boolConst false)) ⟨rfl, rfl⟩ hf hσ
  simp only [uncaughtEvents, hmd, hsum]
  exact .cons ⟨hf, rfl, rfl, he⟩ (.cons ⟨hf, rfl, rfl, he⟩ .nil)

/-- An exception that escapes a procedure without `throws` is simulated. -/
theorem nothrows_goal {cfg : CFG Label IBlock} {t : Label} {c : IRCmd} {cs : List IRCmd}
    {tr : TransferCmd Label CortexExpression} {s s₁ : CState} {v : SemValue}
    {evs : Trace Core.Expression} {ty : LMonoTy} {blk : IBlock}
    (hcmd : EvalIRCmd Γ s c s₁ evs) (hx : s₁.exn = some v)
    (hdt : Sem.semDynTy Γ s.env.factory v = some ty) (hl : cfg.blocks.lookup t = some blk)
    (hh : blk.handlerFor? Γ ty = none) (hth : blk.throws = none)
    (ih : CmdGoal Γ' s c s₁ evs) :
    CfgGoal Γ Γ' (.inBlock cfg t (c :: cs) tr s)
      (evs ++ uncaughtEvents Γ s₁.env.factory s₁.env.store c)
      (.returned { s₁ with exn := none }) := by
  intro F c' hrel
  rcases c' with _ | ⟨cfg', t', cs', tr', s'⟩ | _ | _ <;> try exact absurd hrel id
  obtain ⟨rfl, hcfg, hcs, htr, hs, hF⟩ := hrel
  cases hcs with
  | cons hcc hcs =>
    rename_i c' cs'
    obtain ⟨s₁', evs', h', hs₁, hev⟩ := ih s' c' hs hcc
    have hfe := EvalIRCmd.factory_eq hcmd
    obtain ⟨v', hx', hv⟩ := hs₁.exn_some hx
    obtain ⟨ty', hty', rfl, hd⟩ := hc.exnTy hs₁ hv (hfe ▸ hdt)
    obtain ⟨blk', hl', hth', hh'⟩ := hc.lookup_exn hcfg hl
    have hmd : Sem.IRCmd.md c' = Sem.IRCmd.md c := by
      rw [← md_sig boxTy dynamicTy boxOp c', hcc.1, md_sig]
    have hsum : raiseSummary Γ' c' = raiseSummary Γ c := by
      rw [← raiseSummary_sig boxTy dynamicTy boxOp Γ' c', hcc.1, hc.readBack, raiseSummary_sig]
    exact ⟨_, _, step_one' (.cmd_uncaught_nothrows h' hx' ((EvalIRCmd.factory_eq h') ▸ hty') hl'
      ((hh' ty' hd).trans hh) (hth'.trans hth)),
      hev.append (uncaughtEvents_ren hs₁.fac hs₁.store hmd hsum),
      ⟨hs₁.fac, hs₁.store, hs₁.heap, hs₁.tags, .none, hs₁.times⟩, hfe.trans hF⟩

/-- A call of the unwrap of a nullable reference whose precondition fails is simulated. -/
theorem unwrap_goal {cfg : CFG Label IBlock} {t : Label} {lhs : List Core.Expression.Ident}
    {args : List Expr} {md : MD} {cs : List IRCmd} {tr : TransferCmd Label CortexExpression} {s : CState}
    {p : Procedure} {a : Expr} {n : SemValue} {x : Core.Expression.Ident} {ty : LTy}
    {pre : Precondition} (h1 : Γ.findProcedure? nullableValueName = some p)
    (h2 : p.inputs = [(x, ty)]) (h3 : args = [a])
    (h4 : Sem.ceval Γ s.env.factory s.env.store a = some n) (h5 : pre ∈ p.requires)
    (h6 : UnwrapFails Γ s.env.factory x n pre) {y : Core.Expression.Ident} {w : SemValue}
    {σ₁ : Store} (h7 : lhs = [y])
    (h8 : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store y w)
    (h9 : SafeRef s.env.factory s.heap w)
    (h10 : UpdateState Core.Expression s.env.store y w σ₁) :
    CfgGoal Γ Γ' (.inBlock cfg t (.call lhs nullableValueName args md :: cs) tr s)
      [unwrapEvent Γ s.env.factory x n pre md]
      (.inBlock cfg t cs tr ⟨{ s.env with store := σ₁ }, s.heap, none, s.times⟩) := by
  subst h3 h7
  intro F c' hrel
  rcases c' with _ | ⟨cfg', t', cs', tr', s'⟩ | _ | _ <;> try exact absurd hrel id
  obtain ⟨rfl, hcfg, hcs, htr, hs, hF⟩ := hrel
  cases hcs with
  | cons hcc hcs =>
    rename_i c' cs'
    cases c' with
    | call lhs' n' args' md' =>
      obtain ⟨he, hd, -⟩ := hcc
      simp only [sigIRCmd, mapCmd, IRCmd.call.injEq] at he
      obtain ⟨rfl, rfl, ha, rfl⟩ := he
      have hargs := args_rel ha fun e he => hd e (by simpa [LowerGlobals.cmdExprs] using he)
      cases hargs with
      | cons hr hrs =>
        cases hrs
        obtain ⟨p', hfp', hp⟩ := hc.findProc h1
        obtain ⟨n', hn', hn⟩ := hc.ceval_some hs hr h4
        have hx : p'.inputs.map Prod.fst = [x] := by rw [hp.inputNames, h2]; rfl
        obtain ⟨ty', hin'⟩ : ∃ ty', p'.inputs = [(x, ty')] := by
          rcases hpi : p'.inputs with _ | ⟨⟨x', ty'⟩, _ | _⟩ <;> rw [hpi] at hx <;>
            simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, and_false,
              and_true, List.nil_eq] at hx
          exact ⟨ty', by rw [hx]⟩
        obtain ⟨pre', hpm', hmd, hfr', hpr⟩ := rel₂_mem_left hp.requires_rel pre h5
        have hev := CExprRel.eval (hc.eraseRel hpr) hs.fac (BindsRen.one x.name hn).store
        have hfail : UnwrapFails Γ' s'.env.factory x n' pre' := by
          refine ⟨hfr'.trans h6.1, ?_⟩
          have h := (rel_ofBool_iff box_reserved.1 box_reserved.2 hev false).1 h6.2
          rw [← hs.fac.model.tc] at h
          exact h
        obtain ⟨w₀, hw, -, hvt, hws⟩ := valueOfStoredTy_iff.1 h8
        rcases option_rel_cases (hs.store y) with ⟨hy, -⟩ | ⟨w₁, w₂, hy, -, hw'⟩
        · rw [hw] at hy; cases hy
        rw [hw] at hy
        cases hy
        obtain ⟨w', hww, -⟩ := valRen_exists_right box_reserved.1 hvt hw'.hasCon
          (hw'.sort.symm.trans hws)
        obtain ⟨σ₁', hu', hσ₁⟩ := updateState_ren hs.store hww h10
        have h9' := (safeRef_ren hs.fac hs.heap hww).1 h9
        refine ⟨_, _, step_one' (.unwrapNull hfp' hin' rfl hn' hpm' hfail rfl
          ((valueOfStoredTy_ren hs.fac hs.store hww).1 h8) h9' hu'), .cons ?_ .nil,
          rfl, hcfg, hcs, htr, ⟨hs.fac, hσ₁, hs.heap, hs.tags, .none, hs.times⟩, hF⟩
        simp only [unwrapEvent, preconditionMd, hmd]
        exact ⟨hs.fac, rfl, rfl, hev⟩
    | _ => simp [CmdRel, sigIRCmd, mapCmd] at hcc

end CtxRen

/-! ## The simulation -/

/-- **The runs of LowerDynamic's input are simulated by the output's.** Every run of the input
from a configuration, through blocks, calls and exceptions, is simulated by a run of the output
from every related configuration (`CfgGoal`): by mutual induction over commands, calls, bodies
and steps. -/
theorem CtxRen.trace_sim {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ') {c c₂ : CConfig}
    {evs : Trace Core.Expression} (h : ReflTransTrace (StepCortex Γ (EvalIRCmd Γ)) c evs c₂) :
    CfgGoal Γ Γ' c evs c₂ := by
  refine EvalIRCmd.rec_1
    (motive_1 := fun s c s₁ evs _ => CmdGoal Γ' s c s₁ evs)
    (motive_2 := fun s lhs n args md s₁ evs _ => CallGoal Γ' s lhs n args md s₁ evs)
    (motive_3 := fun p s₀ evs r _ => BodyGoal Γ' p s₀ evs r)
    (motive_4 := fun c evs c' _ => CfgGoal Γ Γ' c evs c')
    (motive_5 := fun c evs c' _ => CfgGoal Γ Γ' c evs c')
    (motive_6 := fun c evs c' _ => CfgGoal Γ Γ' c evs c')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ h
  · exact fun h1 h2 h3 h4 h5 => hc.cmdGoal_base h1 h2 h3 h4 h5
  · exact fun hr hev => hc.cmdGoal_check hr hev
  · exact fun h1 h2 h3 h4 h5 h6 => hc.cmdGoal_baseHeap h1 h2 h3 h4 h5 h6
  · exact fun hn h => hc.cmdGoal_setLoc hn h
  · exact fun h1 h2 h3 h4 h5 h6 => hc.cmdGoal_new h1 h2 h3 h4 h5 h6
  · exact fun h1 h2 h3 h4 h5 => hc.cmdGoal_instanceOf h1 h2 h3 h4 h5
  · exact fun h1 h2 h3 h4 h5 h6 h7 h8 => hc.cmdGoal_newArray h1 h2 h3 h4 h5 h6 h7 h8
  · exact fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      hc.cmdGoal_readElem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  · exact fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      hc.cmdGoal_writeElem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  · exact fun h1 h2 h3 h4 h5 h6 => hc.cmdGoal_arrayLength h1 h2 h3 h4 h5 h6
  · exact fun h1 h2 h3 h4 h5 => hc.cmdGoal_instanceOfComponent h1 h2 h3 h4 h5
  · exact fun hv hs => hc.cmdGoal_throw hv hs
  · exact CtxRen.cmdGoal_snapshot
  · exact fun _ ih => CtxRen.cmdGoal_call ih
  · exact fun hv hdt _ ih => hc.cmdGoal_vcall hv hdt ih
  · exact fun hfp habs hcf hss hnu _ hnd' hrd hgb hrel hup ih =>
      hc.callGoal_normal hfp habs hcf hss hnu hnd' hrd hgb hrel hup ih
  · exact fun hfp habs hcf hss hnu _ hnd' hgb ih =>
      hc.callGoal_raised hfp habs hcf hss hnu hnd' hgb ih
  · exact fun hfp habs hcf hss hhav hht hgr hss₁ hnd' hrd hgb hrel hup =>
      hc.callGoal_abstract hfp habs hcf hss hhav hht hgr hss₁ hnd' hrd hgb hrel hup
  · exact fun hb _ ih => hc.bodyGoal_returned hb ih
  · exact fun hb _ ih => hc.bodyGoal_raised hb ih
  · exact fun c => CtxRen.cfgGoal_refl c
  · exact fun _ _ _ _ _ _ _ ih ih' => CtxRen.cfgGoal_trans ih ih'
  · exact fun _ ih => ih
  · exact fun h hx hty hl hh hst ih => hc.caught_goal h hx hty hl hh hst ih
  · exact fun h hx hty hl hh hth ih => hc.throws_goal h hx hty hl hh hth ih
  · exact fun h hx hty hl hh hth ih => hc.nothrows_goal h hx hty hl hh hth ih
  · exact fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => hc.unwrap_goal h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  · exact fun hl => hc.fetch_goal hl rfl
  · exact fun h ih => CtxRen.stepCmd_goal h rfl rfl ih
  · exact fun hcond => hc.goto_goal true hcond rfl
  · exact fun hcond => hc.goto_goal false hcond rfl
  · exact CtxRen.nondet_goal true rfl
  · exact CtxRen.nondet_goal false rfl
  · exact CtxRen.finish_goal rfl

end

end Cortex.LowerDynamic
