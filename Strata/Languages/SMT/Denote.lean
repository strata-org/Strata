/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.SMT.SmtArray
public import Strata.Languages.SMT.DenoteDatatypes
public import Strata.Languages.Core.SMTEncoder
import Std.Tactic.BVDecide.Normalize.Prop

public section

/-!
# Denotation of SMT terms for the Strata DSL

This module interprets the shallowly embedded SMT term language into Lean
types. The interpretation is partial because not every SMT feature is
currently supported. The core entry point is `denoteTerm`, which builds a
`TermDenoteResult` describing both the type of a term and a semantic interpreter
for it. The surrounding infrastructure tracks the well-formedness of
term and uninterpreted-function contexts so that evaluation is safe.

The denotation uses propositional extensionality (`propext`) and
`Classical.propDecidable` (excluded middle) to make `if`-then-`else` over
`Prop`-valued conditions definable. Downstream correctness proofs
(see `FactoryCorrect.lean`) inherit these dependencies.
-/

open Strata.SMT

theorem List.getElem_of_findIdx?_eq_some {xs : List α} {mkTypeFunType : α → Bool} {i : Nat}
    (h : xs.findIdx? mkTypeFunType = some i) : mkTypeFunType (xs[i]'((List.findIdx?_eq_some_iff_findIdx_eq.mp h).left)) := by
  have ⟨h1, h2⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  exact h2.1

@[expose] def mkTypeFunType (n : Nat) : Type 1 := n.repeat (Type → ·) Type

@[expose] def applyTypeArg {n : Nat} (tf : mkTypeFunType (n + 1)) (α : Type) : mkTypeFunType n :=
  tf α

@[expose] def applyTypeArgs {n : Nat} (tf : mkTypeFunType n) (αs : List Type) (h : αs.length = n) : Type :=
  match n, αs with
  | 0, []          => tf
  | _ + 1, α :: αs => applyTypeArgs (applyTypeArg tf α) αs (propext Nat.add_one_inj ▸ List.length_cons ▸ h)

@[expose] def mkNonemptyPred {n : Nat} (us : mkTypeFunType n) : Prop :=
  match n with
  | 0     => Nonempty us
  | _ + 1 => ∀ (α : Type), mkNonemptyPred (applyTypeArg us α)

theorem applyNonemptyPred {n : Nat} {fα : mkTypeFunType n} (hfα : mkNonemptyPred fα) (αs : List Type) (h : αs.length = n) :
    Nonempty (applyTypeArgs fα αs h) :=
  match n, αs with
  | 0, []          => hfα
  | _ + 1, α :: αs => applyNonemptyPred (hfα α) αs (propext Nat.add_one_inj ▸ List.length_cons ▸ h)

structure USDenote where
  us   : Strata.SMT.Sort
  usΓ  : mkTypeFunType us.arity
  nonempty : mkNonemptyPred usΓ

abbrev USContext := List Strata.SMT.Sort
abbrev USEnvironment := List USDenote

structure USEnvironment.WF (uss : USContext) (Γ : USEnvironment) where
  h : uss.length = Γ.length
  ha : ∀ i, (hi : i < uss.length) → uss[i] = Γ[i].us

/-- Context for type synonyms. Maps a sort name to its type,
    which is assumed to not contain other type synonyms.
    Denotation fails if this is violated -/
abbrev ISContext := Map String TermType

structure SortContext where
  uss : USContext := []
  iss : ISContext := {}
  /-- The datatypes in scope, denoted by `DT.Carrier`. -/
  dts : DT.Decls := []

abbrev SortEnvironment := USEnvironment

abbrev SortEnvironment.WF (sctx : SortContext) (Γ : SortEnvironment) :=
  USEnvironment.WF sctx.uss Γ

structure SortDenoteInput (sctx : SortContext) where
  sΓ : SortEnvironment
  hsΓ : sΓ.WF sctx

abbrev SortDenoteResult (sctx : SortContext) :=
  SortDenoteInput sctx → Type

mutual

@[expose] def substituteIS (iss : ISContext) (ty : TermType) : TermType :=
  match ty with
  | .prim _ => ty
  | .option ty => .option (substituteIS iss ty)
  | .constr id args =>
    match iss.find? id with
    | some ty' => ty'
    | none     => .constr id (substituteISs iss args)

@[expose] def substituteISs (iss : ISContext) (tys : List TermType) : List TermType :=
  match tys with
  | []        => []
  | ty :: tys => substituteIS iss ty :: substituteISs iss tys

end

@[expose] def substituteTermVarIS (isctx : ISContext) (v : TermVar) : TermVar :=
  { v with ty := substituteIS isctx v.ty }

@[expose] def substituteUFIS (isctx : ISContext) (uf : UF) : UF :=
  { uf with args := uf.args.map (substituteIS isctx), out := substituteIS isctx uf.out }

mutual

@[expose] def substituteTermIS (isctx : ISContext) (t : Term) : Term :=
  match t with
  | .prim v =>
    .prim v
  | .var v =>
    .var (substituteTermVarIS isctx v)
  | .none ty =>
    .none (substituteIS isctx ty)
  | .some t =>
    .some (substituteTermIS isctx t)
  | .app (.uf f) as ty =>
    .app (.uf (substituteUFIS isctx f)) (substituteTermISs isctx as) (substituteIS isctx ty)
  | .app op as ty =>
    .app op (substituteTermISs isctx as) (substituteIS isctx ty)
  | .quant q vs tr b =>
    .quant q (vs.map (substituteTermVarIS isctx)) (substituteTermISss isctx tr) (substituteTermIS isctx b)

@[expose] def substituteTermISs (isctx : ISContext) (ts : List Term) : List Term :=
  match ts with
  | [] => []
  | t :: ts => substituteTermIS isctx t :: substituteTermISs isctx ts

@[expose] def substituteTermISss (isctx : ISContext) (tss : List (List Term)) : List (List Term) :=
  match tss with
  | [] => []
  | ts :: rest => substituteTermISs isctx ts :: substituteTermISss isctx rest

end

@[expose] def substituteIFIS (isctx : ISContext) (iF : IF) : IF :=
  { iF with args := iF.args.map (substituteTermVarIS isctx), out := substituteIS isctx iF.out, body := substituteTermIS isctx iF.body }

/-- Interpret primitive SMT types as Lean types, when supported. -/
@[expose] def denotePrimSort (sctx : SortContext) (pty : TermPrimType) : Option (SortDenoteResult sctx) := do
  match pty with
  | .bool => return fun _ => Prop
  | .int => return fun _ => Int
  | .bitvec n => return fun _ => BitVec n
  -- We don't have access to `Real` in `Strata`, so we leave it as `none` for now.
  | .real => none -- fin _ => Real
  | .string => return fun _ => Strata.SmtStr
  | .regex => none

/-- A non-datatype field of a datatype value: a value of a primitive sort. Fields of
other sorts (uninterpreted sorts, arrays, options) are not denoted yet. -/
@[expose] def DtPayload (sctx : SortContext) (sΓ : SortDenoteInput sctx) : Type :=
  Σ pty : TermPrimType, (denotePrimSort sctx pty).elim Unit (fun f => f sΓ)

/-- A payload has the primitive sort it is tagged with. -/
@[expose] def dtSorted (sctx : SortContext) (sΓ : SortDenoteInput sctx) : DT.Sorted (DtPayload sctx sΓ) :=
  ⟨fun p t => t = .prim p.1⟩

/-- Is `id` a datatype declared in `sctx`? -/
@[expose] def SortContext.isDatatype (sctx : SortContext) (id : String) : Bool :=
  DT.declared sctx.dts id

/-- The denotation of a declared datatype sort: the well-sorted carrier values. -/
@[expose] def denoteDtSort (sctx : SortContext) (id : String) : SortDenoteResult sctx :=
  fun sΓ => DT.Carrier sctx.dts (dtSorted sctx sΓ) id

mutual

/--
Interpret an SMT `TermType` as a Lean `Type`, when supported.

Returns `none` when we lack an interpretation (e.g. for reals).

Note: similar to `denoteSort`, but does not attempt to look up type synonyms.
-/
def denoteSortAux (sctx : SortContext) (ty : TermType) : Option (SortDenoteResult sctx) := do
  match ty with
  | .prim pty => denotePrimSort sctx pty
  | .option ty =>
    let ty ← denoteSortAux sctx ty
    return fun sΓ => Option (ty sΓ)
  | .constr "Array" [kTy, vTy] =>
    let kTy ← denoteSortAux sctx kTy
    let vTy ← denoteSortAux sctx vTy
    return fun sΓ => SmtArray (kTy sΓ) (vTy sΓ)
  | .constr id args =>
    if args.isEmpty && sctx.isDatatype id then
      return denoteDtSort sctx id
    else
    match hi : sctx.uss.findIdx? (·.name == id) with
    | some i =>
      have hi := (List.findIdx?_eq_some_iff_findIdx_eq.mp hi).left
      let tys ← denoteSortsAux sctx args
      if h : tys.length = sctx.uss[i].arity then
        return fun ⟨sΓ, hΓ⟩ =>
          have _ : i < sΓ.length := hΓ.h ▸ hi
          applyTypeArgs sΓ[i].usΓ (tys.map (· ⟨sΓ, hΓ⟩)) (List.length_map _ ▸ hΓ.ha i hi ▸ h)
      else
        none
    | none => none

def denoteSortsAux (sctx : SortContext) (tys : List TermType) : Option (List (SortDenoteResult sctx)) := do
  match tys with
  | [] => return []
  | a :: as =>
    let a ← denoteSortAux sctx a
    let as ← denoteSortsAux sctx as
    return a :: as

end

mutual

/--
Interpret an SMT `TermType` as a Lean `Type`, when supported.

Returns `none` when we lack an interpretation (e.g. for reals).
-/
@[expose] def denoteSort (sctx : SortContext) (ty : TermType) : Option (SortDenoteResult sctx) := do
  match ty with
  | .prim pty => denotePrimSort sctx pty
  | .option ty =>
    let ty ← denoteSort sctx ty
    return fun sΓ => Option (ty sΓ)
  | .constr "Array" [kTy, vTy] =>
    let kTy ← denoteSort sctx kTy
    let vTy ← denoteSort sctx vTy
    return fun sΓ => SmtArray (kTy sΓ) (vTy sΓ)
  | .constr id args =>
    if args.isEmpty && sctx.isDatatype id then
      return denoteDtSort sctx id
    else
    match hi : sctx.uss.findIdx? (·.name == id) with
    | some i =>
      have hi := (List.findIdx?_eq_some_iff_findIdx_eq.mp hi).left
      let tys ← denoteSorts sctx args
      if h : tys.length = sctx.uss[i].arity then
        return fun ⟨sΓ, hΓ⟩ =>
          have _ : i < sΓ.length := hΓ.h ▸ hi
          applyTypeArgs sΓ[i].usΓ (tys.map (· ⟨sΓ, hΓ⟩)) (List.length_map _ ▸ hΓ.ha i hi ▸ h)
      else
        none
    | none => match hi : sctx.iss.find? id with
      | some ty => denoteSortAux sctx ty
      | none => none

@[expose] def denoteSorts (sctx : SortContext) (tys : List TermType) : Option (List (SortDenoteResult sctx)) := do
  match tys with
  | [] => return []
  | a :: as =>
    let a ← denoteSort sctx a
    let as ← denoteSorts sctx as
    return a :: as

end

/--
Interpret a function type described by SMT term variables and a return type.

The result is an arrow type `a₁ → … → out` when every argument and the
result type can be interpreted.
-/
@[simp, expose]
def denoteFunSort (sctx : SortContext) (as : List TermType) (out : TermType) : Option (SortDenoteResult sctx) :=
  match as with
  | []      => denoteSort sctx out
  | a :: as => do
    let a ← denoteSort sctx a
    let as ← denoteFunSort sctx as out
    return fun sΓ => a sΓ → as sΓ

theorem denoteSortOption_isSome (h : (denoteSort sctx (.option ty)).isSome) :
    (denoteSort sctx ty).isSome := by
  exact Option.isSome_of_isSome_bind h

theorem isSome_denoteSortOption (h : (denoteSort sctx ty).isSome) :
    (denoteSort sctx (.option ty)).isSome := by
  simp [denoteSort, Option.isSome_bind, h]

theorem denoteSortOption_Some :
  (denoteSort sctx (.option ty)).get h sΓ = Option ((denoteSort sctx ty).get (denoteSortOption_isSome h) sΓ) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (denoteSortOption_isSome h)
  have hopt : denoteSort sctx (.option ty) = some fun sΓ => Option (v sΓ) := by
    simp [denoteSort, hv]
  simp only [Option.get_of_eq_some h hopt, Option.get_of_eq_some _ hv]

theorem denoteSortArray_isSome_key (h : (denoteSort sctx (.constr "Array" [kTy, vTy])).isSome) :
    (denoteSort sctx kTy).isSome := by
  exact Option.isSome_of_isSome_bind h

theorem denoteSortArray_isSome_val (h : (denoteSort sctx (.constr "Array" [kTy, vTy])).isSome) :
    (denoteSort sctx vTy).isSome := by
  simp only [denoteSort, Bind.bind] at h
  rewrite [Option.bind_comm (denoteSort sctx kTy) (denoteSort sctx vTy)] at h
  apply Option.isSome_of_isSome_bind h

theorem denoteSortArray_Some :
  (denoteSort sctx (.constr "Array" [kTy, vTy])).get h sΓ =
   SmtArray ((denoteSort sctx kTy).get (denoteSortArray_isSome_key h) sΓ)
            ((denoteSort sctx vTy).get (denoteSortArray_isSome_val h) sΓ) := by
  -- Name the key and value denotations, then discharge each `Option.get` against
  -- an equation for the option it projects.
  obtain ⟨kv, kp⟩ := Option.isSome_iff_exists.mp (denoteSortArray_isSome_key h)
  obtain ⟨vv, vp⟩ := Option.isSome_iff_exists.mp (denoteSortArray_isSome_val h)
  have harr : denoteSort sctx (.constr "Array" [kTy, vTy])
      = some fun sΓ => SmtArray (kv sΓ) (vv sΓ) := by simp [denoteSort, kp, vp]
  simp only [Option.get_of_eq_some h harr,
             Option.get_of_eq_some _ kp,
             Option.get_of_eq_some _ vp]

/-- A declared datatype sort denotes. -/
theorem denoteSortDt_isSome (hd : sctx.isDatatype d = true) :
    (denoteSort sctx (.constr d [])).isSome := by
  simp [denoteSort, hd]

/-- A declared datatype sort denotes its carrier. -/
theorem denoteSortDt_Some (hd : sctx.isDatatype d = true)
    (h : (denoteSort sctx (.constr d [])).isSome) :
    (denoteSort sctx (.constr d [])).get h sΓ = DT.Carrier sctx.dts (dtSorted sctx sΓ) d := by
  have hdt : denoteSort sctx (.constr d []) = some (denoteDtSort sctx d) := by
    simp [denoteSort, hd]
  simp only [Option.get_of_eq_some h hdt]
  rfl

/-- A primitive sort's denotation, as the payload type of a datatype field sees it. -/
theorem denoteSortPrim_Some (h : (denoteSort sctx (.prim pty)).isSome) :
    (denoteSort sctx (.prim pty)).get h sΓ = (denotePrimSort sctx pty).elim Unit (fun f => f sΓ) := by
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp h
  have hf' : denotePrimSort sctx pty = some f := hf
  simp only [Option.get_of_eq_some h hf, hf', Option.elim]

/-- Can a denoted argument be a field of a datatype value: a primitive sort that denotes,
or a declared datatype sort? -/
@[expose] def dtArgSortOK (sctx : SortContext) : TermType → Bool
  | .prim pty => (denotePrimSort sctx pty).isSome
  | .constr d [] => sctx.isDatatype d
  | _ => false

/-- The value selector `sel` reads from the datatype value `v`, at sort `ty`: the field of
`v`'s own constructor that `sel` names, when its declared sort is `ty`, and `unspec`
otherwise. The field's value is well sorted (`DT.selField_ws`), so it is a value of the
denotation of `ty`. -/
@[expose] def dtSelect (sctx : SortContext) (sΓ : SortDenoteInput sctx) {d : String}
    {cs : List SMTConstructor} (hcs : DT.ctorsOf sctx.dts d = some cs) (sel : String)
    (ty : TermType) (hTy : (denoteSort sctx ty).isSome)
    (unspec : (denoteSort sctx ty).get hTy sΓ)
    (v : DT.Carrier sctx.dts (dtSorted sctx sΓ) d) : (denoteSort sctx ty).get hTy sΓ :=
  match hsf : DT.selField cs v.1 sel with
  | none => unspec
  | some (a, t) =>
    if hty : ty = t then
      have hws : DT.ArgWS sctx.dts (dtSorted sctx sΓ) t a := DT.selField_ws v.2 hcs hsf
      match a, hws with
      | .prim ⟨pty, x⟩, hws =>
        have hp : ty = .prim pty := hty.trans hws.2
        cast (by subst hp; exact (denoteSortPrim_Some hTy).symm) x
      | .dt w, hws =>
        match hds : DT.isDtSort sctx.dts ty with
        | none => unspec
        | some d' =>
          have hw : DT.WS sctx.dts (dtSorted sctx sΓ) d' w := by
            obtain ⟨d'', hd'', hw⟩ := hws
            have hdd : d'' = d' := Option.some.inj ((hty ▸ hd'').symm.trans hds)
            exact hdd ▸ hw
          have hshape := DT.isDtSort_eq_some hds
          cast (by obtain ⟨rfl, hd'⟩ := hshape; exact (denoteSortDt_Some hd' hTy).symm)
            (⟨w, hw⟩ : DT.Carrier sctx.dts (dtSorted sctx sΓ) d')
    else unspec

theorem denoteFunSortCons_isSome (h : (denoteFunSort sctx (a :: as) out).isSome) :
    (denoteSort sctx a).isSome ∧ (denoteFunSort sctx as out).isSome := by
  simp only [denoteFunSort, Option.pure_def, Option.bind_eq_bind,
              Option.isSome_bind, Option.isSome_some, Option.any_true] at h
  have ⟨h1 , h2⟩ := (Option.any_eq_true_iff_get _ _).mp h
  exact ⟨h1, h2⟩


theorem arrow_of_denoteFunSortCons_isSome (h : (denoteFunSort sctx (a :: as) out).isSome) :
    have has := denoteFunSortCons_isSome h
    (denoteFunSort sctx (a :: as) out).get h sΓ =
    ((denoteSort sctx a).get has.left sΓ → (denoteFunSort sctx as out).get has.right sΓ) := by
  intro has
  obtain ⟨va, ha⟩ := Option.isSome_iff_exists.mp has.left
  obtain ⟨vas, has'⟩ := Option.isSome_iff_exists.mp has.right
  have hfun : denoteFunSort sctx (a :: as) out = some fun sΓ => va sΓ → vas sΓ := by
    simp [denoteFunSort, ha, has']
  simp only [Option.get_of_eq_some h hfun, Option.get_of_eq_some _ ha,
             Option.get_of_eq_some _ has']

theorem denoteSortOut_isSome_of_denoteFunSort_isSome (h : (denoteFunSort sctx as out).isSome) :
    (denoteSort sctx out).isSome := by
  induction as
  case nil => exact h
  case cons head tail ih =>
    simp only [denoteFunSort, Option.pure_def, Option.bind_eq_bind,
               Option.isSome_bind, Option.isSome_some, Option.any_true] at h
    have ⟨h1 , h2⟩ := (Option.any_eq_true_iff_get _ _).mp h
    exact ih h2

/--
Runtime value paired with a term-variable declaration and a proof that the
type can be interpreted.
-/
structure TermVarDenote (sΓ : SortDenoteInput sctx) where
  var  : TermVar
  h    : (denoteSort sctx var.ty).isSome
  varΓ : (denoteSort sctx var.ty).get h sΓ

abbrev TermVarContext := List TermVar
abbrev TermVarEnvironment (sΓ : SortDenoteInput sctx) := List (TermVarDenote sΓ)

/-- Forget semantic values, keeping only the declared term variables. -/
def TermVarEnvironment.toContext (tΓ : TermVarEnvironment sΓ) : TermVarContext :=
  tΓ.map (·.var)

/--
Well-formedness predicate ensuring that an interpreted term-variable
environment matches its syntactic context.
-/
structure TermVarEnvironment.WF (vs : TermVarContext) (tΓ : TermVarEnvironment sΓ) where
  h : vs.length = tΓ.length
  ha : ∀ i, (hi : i < vs.length) → vs[i] = tΓ[i].var

/--
Runtime function paired with the corresponding uninterpreted-function
declaration and interpretation witness.
-/
structure UFDenote (sΓ : SortDenoteInput sctx) where
  uf  : UF
  h   : (denoteFunSort sctx uf.args uf.out).isSome
  ufΓ : (denoteFunSort sctx uf.args uf.out).get h sΓ

abbrev UFContext := List UF
abbrev UFEnvironment (sΓ : SortDenoteInput sctx) := List (UFDenote sΓ)

/-- Forget semantic values, keeping only UF declarations. -/
def UFEnvironment.toContext (Γ : UFEnvironment sΓ) : UFContext :=
  Γ.map (·.uf)

/--
Well-formedness predicate ensuring that an interpreted uninterpreted-function
environment aligns with the syntactic declarations.
-/
structure UFEnvironment.WF (ufs : UFContext) (Γ : UFEnvironment sΓ) where
  h : ufs.length = Γ.length
  ha : ∀ i, (hi : i < ufs.length) → ufs[i] = Γ[i].uf

/--
Syntactic context tracking the declared term variables and uninterpreted
functions that may appear in a term.

This is intentionally separate from `TermEnvironment`: an environment contains
strictly more information (semantic values), but denotation judgments are
formulated against syntax-level declarations and then related to environments
via `TermEnvironment.WF`.
-/
structure TermContext where
  vs  : TermVarContext := []
  ufs : UFContext := []

/--
Semantic environment providing Lean values for the elements stored in a
`TermContext`.

Although this could project back to a context (`toContext`), we keep an
explicit `TermContext` parameter in denotation APIs so binder-extension and
lookup steps can be stated over declarations first, with realizability tracked
separately via `WF`.
-/
structure TermEnvironment (sΓ : SortDenoteInput sctx) where
  vs  : TermVarEnvironment sΓ
  ufs : UFEnvironment sΓ

/--
Well-formedness predicate linking a semantic `Environment` with the
corresponding syntactic `Context`.
-/
structure TermEnvironment.WF (tctx : TermContext) (Γ : TermEnvironment sΓ) : Prop where
  hv : Γ.vs.WF tctx.vs
  huf : Γ.ufs.WF tctx.ufs

structure Context where
  sctx : SortContext := {}
  tctx : TermContext := {}

/--
Bundle pairing an environment with a proof that it realises a particular
context. This is the argument given to semantic interpreters.
-/
structure TermDenoteInput (ctx : Context) where
  sΓ : SortEnvironment
  hsΓ : sΓ.WF ctx.sctx
  tΓ : TermEnvironment ⟨sΓ, hsΓ⟩
  htΓ : tΓ.WF ctx.tctx
  /-- Value of integer `div` at a zero divisor, as a function of the dividend.
  SMT-LIB leaves it unspecified, so every model chooses one. -/
  divByZero : Int → Int
  /-- Value of integer `mod` at a zero divisor, as a function of the dividend.
  SMT-LIB leaves it unspecified, so every model chooses one. -/
  modByZero : Int → Int

/--
Result of attempting to interpret a term: carries its type, a proof that the
type is supported, and a semantic interpreter.
-/
structure TermDenoteResult (ctx : Context) where
  ty : TermType
  h : (denoteSort ctx.sctx ty).isSome
  res : (tdi : TermDenoteInput ctx) → (denoteSort ctx.sctx ty).get h ⟨tdi.sΓ, tdi.hsΓ⟩

-- Note: `noncomputable` due to a compiler error
/--
Check that denoted argument types match declared variable types.

If lengths differ, this returns `false`.
-/
@[simp, expose]
noncomputable def argTypesAlign (as : List (TermDenoteResult ctx)) (vs : List TermType) : Bool :=
  match as, vs with
  | [], [] => true
  | a :: as, v :: vs =>
    a.ty == v && argTypesAlign as vs
  | _, _ => false

private theorem argTypesAlign_true_with_len (h : argTypesAlign as vs) (hl : as.length = vs.length) :
  ∀ i, (h : i < as.length) → as[i].ty = (vs[i]'(hl ▸ h)) := fun i hi =>
  match as, vs with
  | [], _ => nomatch h
  | _ :: _, [] =>
    False.elim (by simp at hl)
  | a :: as, v :: vs =>
    match i with
    | 0 => eq_of_beq (Bool.and_eq_true_iff.mp h).left
    | i + 1 =>
      (List.getElem_cons_succ a as i hi).symm ▸ (List.getElem_cons_succ v vs i (hl ▸ hi)).symm ▸
      argTypesAlign_true_with_len (Bool.and_eq_true_iff.mp h).right (Nat.succ.inj hl) i (Nat.lt_of_succ_lt_succ hi)

theorem argTypesAlign_length_eq (h : argTypesAlign as vs) : as.length = vs.length := by
  match as, vs with
  | [], [] => rfl
  | [], _ :: _ => contradiction
  | _ :: _, [] => contradiction
  | _ :: as, _ :: vs =>
    have h' : as.length = vs.length := argTypesAlign_length_eq (Bool.and_eq_true_iff.mp h).right
    simpa using congrArg Nat.succ h'

theorem argTypesAlign_true {as : List (TermDenoteResult ctx)} {vs : List TermType} (h : argTypesAlign as vs) :
  ∀ i, (hi : i < as.length) → as[i].ty = (vs[i]'(argTypesAlign_length_eq h ▸ hi)) :=
  argTypesAlign_true_with_len h (argTypesAlign_length_eq h)

theorem argTypesAlign_arg_types {as : List (TermDenoteResult ctx)} {vs : List TermType} (h : argTypesAlign as vs) :
  ∀ i, (hi : i < as.length) → as[i].ty = (vs[i]'(argTypesAlign_length_eq h ▸ hi)) :=
  argTypesAlign_true h

-- Note: `noncomputable` because of a compiler error
/--
Apply the semantic interpretation of a UF symbol to denoted arguments.
-/
@[simp]
noncomputable def applyUFAux (tdi : TermDenoteInput ctx) (uf : (denoteFunSort ctx.sctx args out).get h ⟨tdi.sΓ, tdi.hsΓ⟩)
  (as : List (TermDenoteResult ctx)) (hl : args.length = as.length) (has : ∀ i, (hi : i < as.length) → as[i].ty = (args[i]'(hl ▸ hi))) :
    (denoteSort ctx.sctx out).get (denoteSortOut_isSome_of_denoteFunSort_isSome h) ⟨tdi.sΓ, tdi.hsΓ⟩ :=
  match args, as with
  | [], []            => uf
  | arg :: _, a :: as =>
    let uf := arrow_of_denoteFunSortCons_isSome h ▸ uf
    have ha : denoteSort ctx.sctx arg = denoteSort ctx.sctx a.ty := has 0 (Nat.zero_lt_succ _) ▸ rfl
    let uf := uf (Option.get_congr ha ▸ a.res tdi)
    applyUFAux tdi uf as (Nat.succ.inj hl) (fun i hi => (has (i + 1) (Nat.succ_lt_succ hi)))

/--
Apply the semantic interpretation of a UF symbol to denoted arguments.
-/
@[simp]
noncomputable def applyUF (tdi : TermDenoteInput ctx) (uf : (denoteFunSort ctx.sctx args out).get h ⟨tdi.sΓ, tdi.hsΓ⟩)
  (as : List (TermDenoteResult ctx)) (hAlign : argTypesAlign as args) :
    (denoteSort ctx.sctx out).get (denoteSortOut_isSome_of_denoteFunSort_isSome h) ⟨tdi.sΓ, tdi.hsΓ⟩ :=
  applyUFAux tdi uf as (argTypesAlign_length_eq hAlign).symm (argTypesAlign_arg_types hAlign)

/--
Shape of a one-variable quantifier binder combinator (`∀` or `∃`).
-/
abbrev QuantVarBinder :=
  {n : String} → {ty : TermType} → (ctx : Context) →
    (hTy : (denoteSort ctx.sctx ty).isSome) →
      let tctx := { ufs := ctx.tctx.ufs, vs := ctx.tctx.vs }
      let v' := { id := n, ty := ty }
      let vs' := v' :: ctx.tctx.vs
      let tctx' := { ufs := ctx.tctx.ufs, vs := vs' }
      (TermDenoteInput ⟨ctx.sctx, tctx'⟩ → Prop) →
      TermDenoteInput ⟨ctx.sctx, tctx⟩ → Prop

/--
Semantics helper for universal quantification.

Given a body interpretation over the context extended with one bound variable
`(n : ty)`, produce the interpretation in the original context by universally
quantifying over all Lean values of the denoted sort `ty`. This also extends
the term environment with the chosen value and carries the corresponding `WF`
proof for the extended context.
-/
@[simp]
def bindForallVar : QuantVarBinder := fun {n} {ty} ctx hTy =>
  let tctx := { ufs := ctx.tctx.ufs, vs := ctx.tctx.vs }
  let v' := { id := n, ty := ty }
  let vs' := v' :: ctx.tctx.vs
  let tctx' : TermContext := { ufs := ctx.tctx.ufs, vs := vs' }
  fun ft' (tdi : TermDenoteInput ⟨ctx.sctx, tctx⟩) =>
    ∀ (x : (denoteSort ctx.sctx v'.ty).get hTy ⟨tdi.sΓ, tdi.hsΓ⟩),
      let v' := { var := v', h := hTy, varΓ := x }
      let vΓ' : TermVarEnvironment ⟨tdi.sΓ, tdi.hsΓ⟩ := v' :: tdi.tΓ.vs
      have hv' : vΓ'.WF vs' :=
        have h' := show _ + _ = _ + _ from tdi.htΓ.hv.h ▸ rfl
        have ha' := fun i hivs => match i with
          | 0 => rfl
          | i + 1 =>
            have hivs' := Nat.lt_of_succ_lt_succ hivs
            have hivΓ := Nat.succ_lt_succ (tdi.htΓ.hv.h ▸ hivs')
            (List.getElem_cons_succ _ ctx.tctx.vs i hivs).symm ▸ (List.getElem_cons_succ _ tdi.tΓ.vs i hivΓ).symm ▸ tdi.htΓ.hv.ha i hivs'
        { h := h', ha := ha' }
      let tdi' : TermDenoteInput ⟨ctx.sctx, tctx'⟩ :=
        { sΓ := tdi.sΓ, hsΓ := tdi.hsΓ, tΓ := { ufs := tdi.tΓ.ufs, vs := vΓ' }, htΓ := { hv := hv', huf := tdi.htΓ.huf },
          divByZero := tdi.divByZero, modByZero := tdi.modByZero }
      ft' tdi'

/--
Semantics helper for existential quantification.

Given a body interpretation over the context extended with one bound variable
`(n : ty)`, produce the interpretation in the original context by existentially
quantifying over Lean values of the denoted sort `ty`. This also extends the
term environment with the chosen witness and carries the corresponding `WF`
proof for the extended context.
-/
@[simp]
def bindExistsVar : QuantVarBinder := fun {n} {ty} ctx hTy =>
  let tctx := { ufs := ctx.tctx.ufs, vs := ctx.tctx.vs }
  let v' := { id := n, ty := ty }
  let vs' := v' :: ctx.tctx.vs
  let tctx' : TermContext := { ufs := ctx.tctx.ufs, vs := vs' }
  fun ft' (tdi : TermDenoteInput ⟨ctx.sctx, tctx⟩) =>
    ∃ (x : (denoteSort ctx.sctx v'.ty).get hTy ⟨tdi.sΓ, tdi.hsΓ⟩),
      let v' := { var := v', h := hTy, varΓ := x }
      let vΓ' : TermVarEnvironment ⟨tdi.sΓ, tdi.hsΓ⟩ := v' :: tdi.tΓ.vs
      have hv' : vΓ'.WF vs' :=
        have h' := show _ + _ = _ + _ from tdi.htΓ.hv.h ▸ rfl
        have ha' := fun i hivs => match i with
          | 0 => rfl
          | i + 1 =>
            have hivs' := Nat.lt_of_succ_lt_succ hivs
            have hivΓ := Nat.succ_lt_succ (tdi.htΓ.hv.h ▸ hivs')
            (List.getElem_cons_succ _ ctx.tctx.vs i hivs).symm ▸ (List.getElem_cons_succ _ tdi.tΓ.vs i hivΓ).symm ▸ tdi.htΓ.hv.ha i hivs'
        { h := h', ha := ha' }
      let tdi' : TermDenoteInput ⟨ctx.sctx, tctx'⟩ :=
        { sΓ := tdi.sΓ, hsΓ := tdi.hsΓ, tΓ := { ufs := tdi.tΓ.ufs, vs := vΓ' }, htΓ := { hv := hv', huf := tdi.htΓ.huf },
          divByZero := tdi.divByZero, modByZero := tdi.modByZero }
      ft' tdi'

def buildQuant (bindVar : QuantVarBinder) (ctx : Context) (vs : List TermVar)
    (hTys : (denoteFunSort ctx.sctx (vs.map (·.ty)) (.prim .bool)).isSome)
    (bodyFt : TermDenoteInput { sctx := ctx.sctx, tctx := { vs := vs.reverse ++ ctx.tctx.vs, ufs := ctx.tctx.ufs } } → Prop)
    (tdi : TermDenoteInput ctx)
    : Prop :=
    match vs with
    | [] => bodyFt tdi
    | { id := n, ty := ty } :: vs =>
      have hTys' := (denoteFunSortCons_isSome hTys).right
      letI ctx' : Context := { sctx := ctx.sctx, tctx := { vs := { id := n, ty := ty } :: ctx.tctx.vs, ufs := ctx.tctx.ufs } }
      have hvs : ({ id := n, ty := ty } :: vs).reverse ++ ctx.tctx.vs = vs.reverse ++ ctx'.tctx.vs :=
        List.reverse_cons ▸ List.append_assoc _ _ _ ▸ rfl
      let ft' := buildQuant bindVar ctx' vs hTys' (hvs ▸ bodyFt)
      bindVar (n := n) (ty := ty) ctx (denoteFunSortCons_isSome hTys).left ft' tdi

def buildExists (ctx : Context) (vs : List TermVar)
    (hTys : (denoteFunSort ctx.sctx (vs.map (·.ty)) (.prim .bool)).isSome)
    (bodyFt : TermDenoteInput { sctx := ctx.sctx, tctx := { vs := vs.reverse ++ ctx.tctx.vs, ufs := ctx.tctx.ufs } } → Prop)
    (tdi : TermDenoteInput ctx)
    : Prop :=
  buildQuant bindExistsVar ctx vs hTys bodyFt tdi

def buildForall (ctx : Context) (vs : List TermVar)
    (hTys : (denoteFunSort ctx.sctx (vs.map (·.ty)) (.prim .bool)).isSome)
    (bodyFt : TermDenoteInput { sctx := ctx.sctx, tctx := { vs := vs.reverse ++ ctx.tctx.vs, ufs := ctx.tctx.ufs } } → Prop)
    (tdi : TermDenoteInput ctx)
    : Prop :=
  buildQuant bindForallVar ctx vs hTys bodyFt tdi



/-- Do the denoted arguments have the declared field sorts, compared by shape, and can the
carrier hold them? -/
@[expose] def dtArgsOK (ctx : Context) : List (TermDenoteResult ctx) → List TermType → Bool
  | [], [] => true
  | ⟨.prim pty, _, _⟩ :: as, .prim pty' :: fs =>
    pty == pty' && (denotePrimSort ctx.sctx pty).isSome && dtArgsOK ctx as fs
  | ⟨.constr d [], _, _⟩ :: as, .constr d' [] :: fs =>
    d == d' && ctx.sctx.isDatatype d && dtArgsOK ctx as fs
  | _, _ => false

/-- The denoted arguments of a constructor application, as `DArg`s of the generic carrier,
with the proof that they are well sorted for the declared field sorts. Total once
`dtArgsOK` holds. -/
noncomputable def dtArgs (ctx : Context) (tdi : TermDenoteInput ctx) :
    (as : List (TermDenoteResult ctx)) → (fs : List TermType) → (hok : dtArgsOK ctx as fs = true) →
    { args : List (DT.DArg (DtPayload ctx.sctx ⟨tdi.sΓ, tdi.hsΓ⟩)) //
      DT.WSArgs ctx.sctx.dts (dtSorted ctx.sctx ⟨tdi.sΓ, tdi.hsΓ⟩) fs args }
  | [], [], _ => ⟨[], .nil⟩
  | ⟨.prim pty, h, res⟩ :: as, .prim pty' :: fs, hok =>
    have hp : pty = pty' := by
      simp only [dtArgsOK, Bool.and_eq_true, beq_iff_eq] at hok; exact hok.1.1
    have hok' : dtArgsOK ctx as fs = true := by
      simp only [dtArgsOK, Bool.and_eq_true] at hok; exact hok.2
    let ⟨rest, hrest⟩ := dtArgs ctx tdi as fs hok'
    let x : DtPayload ctx.sctx ⟨tdi.sΓ, tdi.hsΓ⟩ := ⟨pty', hp ▸ (denoteSortPrim_Some h ▸ res tdi)⟩
    ⟨.prim x :: rest, .prim rfl rfl hrest⟩
  | ⟨.constr d [], h, res⟩ :: as, .constr d' [] :: fs, hok =>
    have hd : d = d' := by
      simp only [dtArgsOK, Bool.and_eq_true, beq_iff_eq] at hok; exact hok.1.1
    have hdt : ctx.sctx.isDatatype d = true := by
      simp only [dtArgsOK, Bool.and_eq_true] at hok; exact hok.1.2
    have hok' : dtArgsOK ctx as fs = true := by
      simp only [dtArgsOK, Bool.and_eq_true] at hok; exact hok.2
    let ⟨rest, hrest⟩ := dtArgs ctx tdi as fs hok'
    let v : DT.Carrier ctx.sctx.dts (dtSorted ctx.sctx ⟨tdi.sΓ, tdi.hsΓ⟩) d :=
      denoteSortDt_Some hdt h ▸ res tdi
    have hds : DT.isDtSort ctx.sctx.dts (.constr d' []) = some d := by
      subst hd; simpa [DT.isDtSort, SortContext.isDatatype] using hdt
    ⟨.dt v.1 :: rest, .dt hds v.2 hrest⟩
  | [], _ :: _, hok => by simp [dtArgsOK] at hok
  | _ :: _, [], hok => by simp [dtArgsOK] at hok
  | ⟨.prim _, _, _⟩ :: _, .option _ :: _, hok => by simp [dtArgsOK] at hok
  | ⟨.prim _, _, _⟩ :: _, .constr _ _ :: _, hok => by simp [dtArgsOK] at hok
  | ⟨.constr _ [], _, _⟩ :: _, .prim _ :: _, hok => by simp [dtArgsOK] at hok
  | ⟨.constr _ [], _, _⟩ :: _, .option _ :: _, hok => by simp [dtArgsOK] at hok
  | ⟨.constr _ [], _, _⟩ :: _, .constr _ (_ :: _) :: _, hok => by simp [dtArgsOK] at hok
  | ⟨.constr _ (_ :: _), _, _⟩ :: _, _ :: _, hok => by simp [dtArgsOK] at hok
  | ⟨.option _, _, _⟩ :: _, _ :: _, hok => by simp [dtArgsOK] at hok

/-- A single denoted argument aligns with its own sort. -/
theorem argTypesAlign_self (a : TermDenoteResult ctx) : argTypesAlign [a] [a.ty] = true := by
  simp [argTypesAlign]

mutual

/-
Noncomputable because of `ite` case. Two conditions are needed to make this function computable:
- Disallow quantifiers in the condition of `ite`.
- Return a proof of decidability for each other `Prop`.
-/
/--
Attempt to interpret a single SMT term under `ctx`, returning its Lean type
and semantics when successful.
-/
@[expose] noncomputable def denoteTerm (ctx : Context) (t : Term) : Option (TermDenoteResult ctx) := do
  match t with
  -- Variable lookup: if `v` is declared in `ctx.tctx.vs` and its sort can be
  -- interpreted, return the corresponding semantic value from `tdi.tΓ.vs`.
  -- The proof terms below only transport this value across context/WF equalities.
  | .var v@hv:{ id := n, ty := ty } =>
    if hTy : (denoteSort ctx.sctx v.ty).isSome then
      match h : ctx.tctx.vs.findIdx? (· == v) with
      | some i =>
        have hi := (List.findIdx?_eq_some_iff_findIdx_eq.mp h).left
        have hiv := of_decide_eq_true (List.getElem_of_findIdx?_eq_some h)
        let ft (tdi : TermDenoteInput ctx) :=
          have _ : i < tdi.tΓ.vs.length := tdi.htΓ.hv.h ▸ hi
          have hvΓ : denoteSort ctx.sctx v.ty = denoteSort ctx.sctx tdi.tΓ.vs[i].var.ty := hiv.symm ▸ tdi.htΓ.hv.ha i hi ▸ rfl
          Option.get_congr hvΓ ▸ tdi.tΓ.vs[i].varΓ
        return ⟨v.ty, hTy, ft⟩
      | none => none
    else
      none
  -- UF application: lookup the UF symbol in `ctx.tctx.ufs`, denote arguments,
  -- check argument-type alignment, then apply the UF interpretation from
  -- `tdi.tΓ.ufs` to the denoted arguments.
  | .app (.uf uf) as _ =>
    if hTys : (denoteFunSort ctx.sctx uf.args uf.out).isSome then
      match h : ctx.tctx.ufs.findIdx? (· == uf) with
      | some i =>
        let as ← denoteTerms ctx as
        if hufas : argTypesAlign as uf.args then
          have hi := (List.findIdx?_eq_some_iff_findIdx_eq.mp h).left
          have hiuf := of_decide_eq_true (List.getElem_of_findIdx?_eq_some h)
          let ft (tdi : TermDenoteInput ctx) :=
            have _ : i < tdi.tΓ.ufs.length := tdi.htΓ.huf.h ▸ hi
            have hufΓ : denoteFunSort ctx.sctx uf.args uf.out = denoteFunSort ctx.sctx tdi.tΓ.ufs[i].uf.args tdi.tΓ.ufs[i].uf.out :=
              hiuf.symm ▸ tdi.htΓ.huf.ha i hi ▸ rfl
            @applyUF ctx uf.args uf.out hTys tdi
              (Option.get_congr hufΓ ▸ tdi.tΓ.ufs[i].ufΓ) as hufas
          return ⟨uf.out, denoteSortOut_isSome_of_denoteFunSort_isSome hTys, ft⟩
        else
          none
      | none => none
    else
      none
  -- Quantifiers
  | .quant .all vs _ t =>
    if hTys : (denoteFunSort ctx.sctx (vs.map (·.ty)) (.prim .bool)).isSome then
      let tctx : Context := { sctx := ctx.sctx, tctx := { vs := vs.reverse ++ ctx.tctx.vs, ufs := ctx.tctx.ufs } }
      let ⟨.prim .bool, _, tFt⟩ ← denoteTerm tctx t | none
      return ⟨.prim .bool, rfl, buildForall ctx vs hTys tFt⟩
    else
      none
  | .quant .exist vs _ t =>
    if hTys : (denoteFunSort ctx.sctx (vs.map (·.ty)) (.prim .bool)).isSome then
      let tctx : Context := { sctx := ctx.sctx, tctx := { vs := vs.reverse ++ ctx.tctx.vs, ufs := ctx.tctx.ufs } }
      let ⟨.prim .bool, _, tFt⟩ ← denoteTerm tctx t | none
      return ⟨.prim .bool, rfl, buildExists ctx vs hTys tFt⟩
    else
      none
  -- SMT-Lib core theory
  | .prim (.bool b) =>
    if b = true then return ⟨.prim .bool, rfl, fun _ => True⟩ else return ⟨.prim .bool, rfl, fun _ => False⟩
  | .app .not [a] _ =>
    let ⟨.prim .bool, h, a⟩ ← denoteTerm ctx a | none
    return ⟨.prim .bool, h, fun Γ => ¬a Γ⟩
  | .app .and as _ =>
    let as ← denoteTerms ctx as
    leftAssoc ctx (.prim .bool) rfl (fun _ => And) as
  | .app .or as _ =>
    let as ← denoteTerms ctx as
    leftAssoc ctx (.prim .bool) rfl (fun _ => Or) as
  | .app .eq as _ =>
    let (a@⟨ty, h, _⟩ :: as) ← denoteTerms ctx as | none
    chainable ctx ty h (fun sdi => @Eq ((denoteSort ctx.sctx ty).get h sdi)) (a :: as)
  | .app .ite [c, a, b] rt =>
    let ⟨.prim .bool, _, c⟩ ← denoteTerm ctx c | none
    let ⟨ty₁, h₁, a⟩ ← denoteTerm ctx a
    let ⟨ty₂, _, b⟩ ← denoteTerm ctx b
    if h₁₂ : ty₁ = ty₂ then
      return ⟨ty₁, h₁, fun Γ => @ite _ (c Γ) (Classical.propDecidable (c Γ)) (a Γ) (h₁₂ ▸ b Γ)⟩
    else
      none
  | .app .implies as _ =>
    let as ← denoteTerms ctx as
    rightAssoc ctx (.prim .bool) rfl (fun _ p q => p → q) as
  -- SMT-Lib theory of integers
  | .app .le as _ =>
    let as ← denoteTerms ctx as
    chainable ctx (.prim .int) rfl (fun _ => @LE.le Int _) as
  | .app .lt as _ =>
    let as ← denoteTerms ctx as
    chainable ctx (.prim .int) rfl (fun _ => @LT.lt Int _) as
  | .app .ge as _ =>
    let as ← denoteTerms ctx as
    chainable ctx (.prim .int) rfl (fun _ => @GE.ge Int _) as
  | .app .gt as _ =>
    let as ← denoteTerms ctx as
    chainable ctx (.prim .int) rfl (fun _ => @GT.gt Int _) as
  | .prim (.int x) =>
    return ⟨.prim .int, rfl, fun _ => x⟩
  | .app .neg [x] _ =>
    let ⟨.prim .int, _, x⟩ ← denoteTerm ctx x | none
    return ⟨.prim .int, rfl, fun Γ => @Neg.neg Int _ (x Γ)⟩
  | .app .sub as _ =>
    let as ← denoteTerms ctx as
    leftAssoc ctx (.prim .int) rfl (fun _ => @HSub.hSub Int Int Int _) as
  | .app .add as _ =>
    let as ← denoteTerms ctx as
    leftAssoc ctx (.prim .int) rfl (fun _ => @HAdd.hAdd Int Int Int _) as
  | .app .mul as _ =>
    let as ← denoteTerms ctx as
    leftAssoc ctx (.prim .int) rfl (fun _ => @HMul.hMul Int Int Int _) as
  -- SMT-LIB leaves `div` and `mod` by zero unspecified, so at a zero divisor they
  -- read the environment's `divByZero`/`modByZero` instead of Lean's `x / 0 = 0`
  -- and `x % 0 = x`. The test uses `Int.decEq`, so that the goal built for a
  -- query is definitionally its denotation.
  -- Both are binary, as in SMT-LIB and in what the encoder emits; any other arity
  -- has no denotation, so `gen_smt_vcs` refuses it.
  | .app .div [x, y] _ =>
    let ⟨.prim .int, _, x⟩ ← denoteTerm ctx x | none
    let ⟨.prim .int, _, y⟩ ← denoteTerm ctx y | none
    return ⟨.prim .int, rfl, fun Γ =>
      @ite Int (@Eq Int (y Γ) 0) (Int.decEq (y Γ) 0) (Γ.divByZero (x Γ)) (@HDiv.hDiv Int Int Int _ (x Γ) (y Γ))⟩
  | .app .mod [x, y] _ =>
    let ⟨.prim .int, _, x⟩ ← denoteTerm ctx x | none
    let ⟨.prim .int, _, y⟩ ← denoteTerm ctx y | none
    return ⟨.prim .int, rfl, fun Γ =>
      @ite Int (@Eq Int (y Γ) 0) (Int.decEq (y Γ) 0) (Γ.modByZero (x Γ)) (@HMod.hMod Int Int Int _ (x Γ) (y Γ))⟩
  | .app .abs [x] _ =>
    let ⟨.prim .int, _, x⟩ ← denoteTerm ctx x | none
    return ⟨.prim .int, rfl, fun Γ => @ite Int (@LT.lt Int _ (x Γ) 0) (Int.decLt (x Γ) 0) (@Neg.neg Int _ (x Γ)) (x Γ)⟩
  -- SMT-Lib theory of bitvectors
  | .prim (.bitvec (n := n) bv) =>
    return ⟨.prim (.bitvec n), rfl, fun _ => bv⟩
  | .app .bvneg [x] _ =>
    let ⟨.prim (.bitvec n), _, x⟩ ← denoteTerm ctx x | none
    return ⟨.prim (.bitvec n), rfl, fun Γ => @Neg.neg (BitVec n) _ (x Γ)⟩
  | .app .bvadd as _ =>
    let (a@⟨.prim (.bitvec n), h, _⟩ :: as) ← denoteTerms ctx as | none
    leftAssoc ctx (.prim (.bitvec (n := n))) rfl (fun _ => @HAdd.hAdd (BitVec n) (BitVec n) (BitVec n) _) (a :: as)
  | .app .bvsub as _ =>
    let (a@⟨.prim (.bitvec n), h, _⟩ :: as) ← denoteTerms ctx as | none
    -- Note: `bvsub` is not declared as `:left-assoc` in SMT-Lib, but we treat it as such here.
    leftAssoc ctx (.prim (.bitvec (n := n))) rfl (fun _ => @HSub.hSub (BitVec n) (BitVec n) (BitVec n) _) (a :: as)
  | .app .bvmul as _ =>
    let (a@⟨.prim (.bitvec n), h, _⟩ :: as) ← denoteTerms ctx as | none
    leftAssoc ctx (.prim (.bitvec (n := n))) rfl (fun _ => @HMul.hMul (BitVec n) (BitVec n) (BitVec n) _) (a :: as)
  | .app .bvnot [x] _ =>
    let ⟨.prim (.bitvec n), _, x⟩ ← denoteTerm ctx x | none
    return ⟨.prim (.bitvec n), rfl, fun Γ => @Complement.complement (BitVec n) _ (x Γ)⟩
  | .app .bvand as _ =>
    let (a@⟨.prim (.bitvec n), h, _⟩ :: as) ← denoteTerms ctx as | none
    leftAssoc ctx (.prim (.bitvec (n := n))) rfl (fun _ => @HAnd.hAnd (BitVec n) (BitVec n) (BitVec n) _) (a :: as)
  | .app .bvor as _ =>
    let (a@⟨.prim (.bitvec n), h, _⟩ :: as) ← denoteTerms ctx as | none
    leftAssoc ctx (.prim (.bitvec (n := n))) rfl (fun _ => @HOr.hOr (BitVec n) (BitVec n) (BitVec n) _) (a :: as)
  | .app .bvxor as _ =>
    let (a@⟨.prim (.bitvec n), h, _⟩ :: as) ← denoteTerms ctx as | none
    -- Note: `bvxor` is not declared as `:left-assoc` in SMT-Lib, but we treat it as such here.
    leftAssoc ctx (.prim (.bitvec (n := n))) rfl (fun _ => @HXor.hXor (BitVec n) (BitVec n) (BitVec n) _) (a :: as)
  | .app .bvshl [x, y] _ =>
    let ⟨.prim (.bitvec n), _, x⟩ ← denoteTerm ctx x | none
    let ⟨.prim (.bitvec m), _, y⟩ ← denoteTerm ctx y | none
    -- Note: SMT-Lib does not allow `bvshl` to have different sizes for its two arguments, but we
    -- allow it here for convenience.
    return ⟨.prim (.bitvec n), rfl, fun Γ => @HShiftLeft.hShiftLeft (BitVec n) (BitVec m) (BitVec n) _ (x Γ) (y Γ)⟩
  | .app .bvlshr [x, y] _ =>
    let ⟨.prim (.bitvec n), _, x⟩ ← denoteTerm ctx x | none
    let ⟨.prim (.bitvec m), _, y⟩ ← denoteTerm ctx y | none
    -- Note: SMT-Lib does not allow `bvlshr` to have different sizes for its two arguments, but we
    -- allow it here for convenience.
    return ⟨.prim (.bitvec n), rfl, fun Γ => @HShiftRight.hShiftRight (BitVec n) (BitVec m) (BitVec n) _ (x Γ) (y Γ)⟩
  | .app .bvashr [x, y] _ =>
    let ⟨.prim (.bitvec n), _, x⟩ ← denoteTerm ctx x | none
    let ⟨.prim (.bitvec m), _, y⟩ ← denoteTerm ctx y | none
    -- Note: SMT-Lib does not allow `bvashr` to have different sizes for its two arguments, but we
    -- allow it here for convenience.
    return ⟨.prim (.bitvec n), rfl, fun Γ => BitVec.sshiftRight' (x Γ) (y Γ)⟩
  | .app .bvslt [x, y] _ =>
    let ⟨.prim (.bitvec n), _, x⟩ ← denoteTerm ctx x | none
    let ⟨.prim (.bitvec m), _, y⟩ ← denoteTerm ctx y | none
    if h : n = m then
      return ⟨.prim .bool, rfl, fun Γ => BitVec.slt (x Γ) (h ▸ y Γ) = true⟩
    else
      none
  | .app .bvsle [x, y] _ =>
    let ⟨.prim (.bitvec n), _, x⟩ ← denoteTerm ctx x | none
    let ⟨.prim (.bitvec m), _, y⟩ ← denoteTerm ctx y | none
    if h : n = m then
      return ⟨.prim .bool, rfl, fun Γ => BitVec.sle (x Γ) (h ▸ y Γ) = true⟩
    else
      none
  | .app .bvult [x, y] _ =>
    let ⟨.prim (.bitvec n), _, x⟩ ← denoteTerm ctx x | none
    let ⟨.prim (.bitvec m), _, y⟩ ← denoteTerm ctx y | none
    if h : n = m then
      return ⟨.prim .bool, rfl, fun Γ => @LT.lt (BitVec n) _ (x Γ) (h ▸ y Γ)⟩
    else
      none
  | .app .bvsge [x, y] _ =>
    let ⟨.prim (.bitvec n), _, x⟩ ← denoteTerm ctx x | none
    let ⟨.prim (.bitvec m), _, y⟩ ← denoteTerm ctx y | none
    if h : n = m then
      return ⟨.prim .bool, rfl, fun Γ => BitVec.sle (h ▸ y Γ) (x Γ) = true⟩
    else
      none
  | .app .bvsgt [x, y] _ =>
    let ⟨.prim (.bitvec n), _, x⟩ ← denoteTerm ctx x | none
    let ⟨.prim (.bitvec m), _, y⟩ ← denoteTerm ctx y | none
    if h : n = m then
      return ⟨.prim .bool, rfl, fun Γ => BitVec.slt (h ▸ y Γ) (x Γ) = true⟩
    else
      none
  | .app .bvule [x, y] _ =>
    let ⟨.prim (.bitvec n), _, x⟩ ← denoteTerm ctx x | none
    let ⟨.prim (.bitvec m), _, y⟩ ← denoteTerm ctx y | none
    if h : n = m then
      return ⟨.prim .bool, rfl, fun Γ => @LE.le (BitVec n) _ (x Γ) (h ▸ y Γ)⟩
    else
      none
  | .app .bvugt [x, y] _ =>
    let ⟨.prim (.bitvec n), _, x⟩ ← denoteTerm ctx x | none
    let ⟨.prim (.bitvec m), _, y⟩ ← denoteTerm ctx y | none
    if h : n = m then
      return ⟨.prim .bool, rfl, fun Γ => @GT.gt (BitVec n) _ (x Γ) (h ▸ y Γ)⟩
    else
      none
  | .app .bvuge [x, y] _ =>
    let ⟨.prim (.bitvec n), _, x⟩ ← denoteTerm ctx x | none
    let ⟨.prim (.bitvec m), _, y⟩ ← denoteTerm ctx y | none
    if h : n = m then
      return ⟨.prim .bool, rfl, fun Γ => @GE.ge (BitVec n) _ (x Γ) (h ▸ y Γ)⟩
    else
      none
  | .app .bvudiv [x, y] _ =>
    let ⟨.prim (.bitvec n), _, x⟩ ← denoteTerm ctx x | none
    let ⟨.prim (.bitvec m), _, y⟩ ← denoteTerm ctx y | none
    if h : n = m then
      return ⟨.prim (.bitvec n), rfl, fun Γ => BitVec.smtUDiv (x Γ) (h ▸ y Γ)⟩
    else
      none
  | .app .bvurem [x, y] _ =>
    let ⟨.prim (.bitvec n), _, x⟩ ← denoteTerm ctx x | none
    let ⟨.prim (.bitvec m), _, y⟩ ← denoteTerm ctx y | none
    if h : n = m then
      return ⟨.prim (.bitvec n), rfl, fun Γ => @HMod.hMod (BitVec n) (BitVec n) (BitVec n) _ (x Γ) (h ▸ y Γ)⟩
    else
      none
  | .app .bvsdiv [x, y] _ =>
    let ⟨.prim (.bitvec n), _, x⟩ ← denoteTerm ctx x | none
    let ⟨.prim (.bitvec m), _, y⟩ ← denoteTerm ctx y | none
    if h : n = m then
      return ⟨.prim (.bitvec n), rfl, fun Γ => BitVec.smtSDiv (x Γ) (h ▸ y Γ)⟩
    else
      none
  | .app .bvsrem [x, y] _ =>
    let ⟨.prim (.bitvec n), _, x⟩ ← denoteTerm ctx x | none
    let ⟨.prim (.bitvec m), _, y⟩ ← denoteTerm ctx y | none
    if h : n = m then
      return ⟨.prim (.bitvec n), rfl, fun Γ => BitVec.srem (x Γ) (h ▸ y Γ)⟩
    else
      none
  | .app .bvnego [x] _ =>
    let ⟨.prim (.bitvec n), _, x⟩ ← denoteTerm ctx x | none
    return ⟨.prim .bool, rfl, fun Γ => BitVec.negOverflow (x Γ) = true⟩
  | .app .bvsaddo [x, y] _ =>
    let ⟨.prim (.bitvec n), _, x⟩ ← denoteTerm ctx x | none
    let ⟨.prim (.bitvec m), _, y⟩ ← denoteTerm ctx y | none
    if h : n = m then
      return ⟨.prim .bool, rfl, fun Γ => BitVec.saddOverflow (x Γ) (h ▸ y Γ) = true⟩
    else
      none
  | .app .bvssubo [x, y] _ =>
    let ⟨.prim (.bitvec n), _, x⟩ ← denoteTerm ctx x | none
    let ⟨.prim (.bitvec m), _, y⟩ ← denoteTerm ctx y | none
    if h : n = m then
      return ⟨.prim .bool, rfl, fun Γ => BitVec.ssubOverflow (x Γ) (h ▸ y Γ) = true⟩
    else
      none
  | .app .bvsmulo [x, y] _ =>
    let ⟨.prim (.bitvec n), _, x⟩ ← denoteTerm ctx x | none
    let ⟨.prim (.bitvec m), _, y⟩ ← denoteTerm ctx y | none
    if h : n = m then
      return ⟨.prim .bool, rfl, fun Γ => BitVec.smulOverflow (x Γ) (h ▸ y Γ) = true⟩
    else
      none
  | .app .bvconcat [x, y] _ =>
    let ⟨.prim (.bitvec n), _, x⟩ ← denoteTerm ctx x | none
    let ⟨.prim (.bitvec m), _, y⟩ ← denoteTerm ctx y | none
    return ⟨.prim (.bitvec (n + m)), rfl, fun Γ => @HAppend.hAppend (BitVec n) (BitVec m) (BitVec (n + m)) _ (x Γ) (y Γ)⟩
  | .app (.zero_extend i) [x] _ =>
    let ⟨.prim (.bitvec n), _, x⟩ ← denoteTerm ctx x | none
    return ⟨.prim (.bitvec (n + i)), rfl, fun Γ => BitVec.zeroExtend (n + i) (x Γ)⟩
  | .app .ubv_to_int [x] _ =>
    let ⟨.prim (.bitvec _), _, x⟩ ← denoteTerm ctx x | none
    return ⟨.prim .int, rfl, fun Γ => Int.ofNat (x Γ).toNat⟩
  | .app .sbv_to_int [x] _ =>
    let ⟨.prim (.bitvec _), _, x⟩ ← denoteTerm ctx x | none
    return ⟨.prim .int, rfl, fun Γ => (x Γ).toInt⟩
  | .app (.int_to_bv n) [x] _ =>
    let ⟨.prim .int, _, x⟩ ← denoteTerm ctx x | none
    return ⟨.prim (.bitvec n), rfl, fun Γ => BitVec.ofInt n (x Γ)⟩
  | .app (.extract hi lo) [x] _ =>
    let ⟨.prim (.bitvec _), _, x⟩ ← denoteTerm ctx x | none
    return ⟨.prim (.bitvec (hi + 1 - lo)), rfl, fun Γ => BitVec.extractLsb' lo (hi + 1 - lo) (x Γ)⟩
  -- SMT-Lib theory of strings
  | .prim (.string s) =>
    return ⟨.prim .string, rfl, fun _ => s⟩
  | .app .str_length [s] _ =>
    let ⟨.prim .string, _, s⟩ ← denoteTerm ctx s | none
    return ⟨.prim .int, rfl, fun Γ => Int.ofNat (s Γ).length⟩
  | .app .str_concat as _ =>
    let as ← denoteTerms ctx as
    leftAssoc ctx (.prim .string) rfl
      (fun _ => @HAppend.hAppend Strata.SmtStr Strata.SmtStr Strata.SmtStr _) as
  -- Option datatype
  | .app .option_get [a] _ =>
    let ⟨.option ty, h, a⟩ ← denoteTerm ctx a | none
    none
    -- Semantic mismatch with SMT-Lib: `Option.get a` requires a default value if `a` is `none` in Lean,
    -- but is a UF in SMT-Lib.
    -- return ⟨ty, denoteSortOption_isSome h, fun Γ => (denoteSortOption_Some ▸ a Γ).getD ??⟩
  | .none ty =>
    if h : (denoteSort ctx.sctx ty).isSome then
      return ⟨.option ty, isSome_denoteSortOption h, fun _ => denoteSortOption_Some ▸ none⟩
    else
      none
  | .some a =>
    let ⟨ty, h, a⟩ ← denoteTerm ctx a
    return ⟨.option ty, isSome_denoteSortOption h, fun Γ => denoteSortOption_Some ▸ some (a Γ)⟩
  -- Array datatype
  | .app .select [x, i] _ =>
    let ⟨.constr "Array" [αTy, βTy], h, x⟩ ← denoteTerm ctx x | none
    let ⟨αTy', _, i⟩ ← denoteTerm ctx i
    if hα' : αTy' = αTy then
      return ⟨βTy, denoteSortArray_isSome_val h, fun Γ => (denoteSortArray_Some ▸ x Γ).select (hα' ▸ i Γ)⟩
    else
      none
  | .app .store [x, i, v] _ =>
    let ⟨.constr "Array" [αTy, βTy], h, x⟩ ← denoteTerm ctx x | none
    let ⟨αTy', _, i⟩ ← denoteTerm ctx i
    let ⟨βTy', _, v⟩ ← denoteTerm ctx v
    if hαβ : αTy' = αTy ∧ βTy' = βTy then
      return ⟨.constr "Array" [αTy, βTy], h, fun Γ => denoteSortArray_Some ▸
              @SmtArray.store _ _ (Classical.typeDecidableEq _) (denoteSortArray_Some ▸ x Γ) (hαβ.left ▸ i Γ) (hαβ.right ▸ v Γ)⟩
    else
      none
  -- Datatypes: tester `is-c` on a value of a declared datatype sort
  | .app (.datatype_op .tester c) [a] _ =>
    let ⟨.constr d [], h, a⟩ ← denoteTerm ctx a | none
    match hcs : DT.ctorsOf ctx.sctx.dts d with
    | none => none
    | some cs =>
      if (DT.ctorNamed cs c).isSome then
        return ⟨.prim .bool, rfl, fun Γ =>
          DT.tester c (denoteSortDt_Some (DT.declared_of_ctorsOf hcs) h ▸ a Γ)⟩
      else none
  -- Datatypes: constructor application, at the declared field sorts
  | .app (.datatype_op .constructor c) as (.constr d []) =>
    match hcs : DT.ctorsOf ctx.sctx.dts d with
    | none => none
    | some cs =>
      match hc : DT.ctorNamed cs c with
      | none => none
      | some ctor =>
        let as ← denoteTerms ctx as
        if hok : dtArgsOK ctx as (ctor.args.map (·.2)) = true then
          have hd : ctx.sctx.isDatatype d = true := DT.declared_of_ctorsOf hcs
          return ⟨.constr d [], denoteSortDt_isSome hd, fun Γ =>
            let ⟨args, hargs⟩ := dtArgs ctx Γ as (ctor.args.map (·.2)) hok
            (denoteSortDt_Some hd (denoteSortDt_isSome hd)).symm ▸
              (⟨.mk c args, .mk hcs hc hargs⟩ :
                DT.Carrier ctx.sctx.dts (dtSorted ctx.sctx ⟨Γ.sΓ, Γ.hsΓ⟩) d)⟩
        else none
  -- Datatypes: selector, reading the field back at its sort; on another constructor the
  -- value is that of the uninterpreted function `<sel>$unspec`, declared per selector
  | .app (.datatype_op .selector sel) [a] ty =>
    let ⟨.constr d [], h, a⟩ ← denoteTerm ctx a | none
    match hcs : DT.ctorsOf ctx.sctx.dts d with
    | none => none
    | some cs =>
      match DT.findSel cs sel with
      | none => none
      | some (_, _, fty) =>
        if ty = fty then
          if hTy : (denoteSort ctx.sctx ty).isSome then
            let uf : UF := { id := sel ++ "$unspec", args := [.constr d []], out := ty }
            if hTys : (denoteFunSort ctx.sctx uf.args uf.out).isSome then
              match hu : ctx.tctx.ufs.findIdx? (· == uf) with
              | none => none
              | some i =>
                have hi := (List.findIdx?_eq_some_iff_findIdx_eq.mp hu).left
                have hiuf := of_decide_eq_true (List.getElem_of_findIdx?_eq_some hu)
                let aRes : TermDenoteResult ctx := ⟨.constr d [], h, a⟩
                have hufas : argTypesAlign [aRes] uf.args = true := argTypesAlign_self aRes
                return ⟨ty, hTy, fun Γ =>
                    -- the unspecified value: the UF applied to the argument
                    let unspec : (denoteSort ctx.sctx ty).get hTy ⟨Γ.sΓ, Γ.hsΓ⟩ :=
                      have _ : i < Γ.tΓ.ufs.length := Γ.htΓ.huf.h ▸ hi
                      have hufΓ : denoteFunSort ctx.sctx uf.args uf.out =
                          denoteFunSort ctx.sctx Γ.tΓ.ufs[i].uf.args Γ.tΓ.ufs[i].uf.out :=
                        hiuf.symm ▸ Γ.htΓ.huf.ha i hi ▸ rfl
                      @applyUF ctx uf.args uf.out hTys Γ
                        (Option.get_congr hufΓ ▸ Γ.tΓ.ufs[i].ufΓ) [aRes] hufas
                    dtSelect ctx.sctx ⟨Γ.sΓ, Γ.hsΓ⟩ hcs sel ty hTy unspec
                      (denoteSortDt_Some (DT.declared_of_ctorsOf hcs) h ▸ a Γ)⟩
            else none
          else none
        else none
  | _ => none

-- Note: Using `List.mapM` breaks definitional equality for some reason, so we use a recursive function instead.
/--
Interpret every term in a list, short-circuiting if any sub-term fails.
-/
@[expose] noncomputable def denoteTerms (ctx : Context) (ts : List Term) : Option (List (TermDenoteResult ctx)) := do
  match ts with
  | [] => return []
  | a :: as =>
    let a ← denoteTerm ctx a
    let as ← denoteTerms ctx as
    return a :: as

@[expose] noncomputable def leftAssoc (ctx : Context) (ty : TermType) (h : (denoteSort ctx.sctx ty).isSome)
    (op : (sdi : SortDenoteInput ctx.sctx) → (denoteSort ctx.sctx ty).get h sdi → (denoteSort ctx.sctx ty).get h sdi → (denoteSort ctx.sctx ty).get h sdi)
    (ts : List (TermDenoteResult ctx)) : Option (TermDenoteResult ctx) := do
  let t₁ :: t₂ :: ts := ts | none
  let ⟨ty₁, _, ft₁⟩ := t₁
  if h₁ : ty₁ = ty then
    let ⟨ty₂, _, ft₂⟩ := t₂
    if h₂ : ty₂ = ty then
      go (fun (tdi : TermDenoteInput ctx) => op ⟨tdi.sΓ, tdi.hsΓ⟩ (h₁ ▸ ft₁ tdi) (h₂ ▸ ft₂ tdi)) ts
    else
      none
  else
    none
where
  go (ft : (tdi : TermDenoteInput ctx) → (denoteSort ctx.sctx ty).get h ⟨tdi.sΓ, tdi.hsΓ⟩) (ts : List (TermDenoteResult ctx)) : Option (TermDenoteResult ctx) := do match ts with
    | []      => return ⟨ty, h, ft⟩
    | t :: ts =>
      let ⟨ty', _, ft'⟩ := t
      if h' : ty' = ty then
        go (fun (tdi : TermDenoteInput ctx) => op ⟨tdi.sΓ, tdi.hsΓ⟩ (ft tdi) (h' ▸ ft' tdi)) ts
      else
        none

noncomputable def rightAssoc (ctx : Context) (ty : TermType) (h : (denoteSort ctx.sctx ty).isSome)
    (op : (sdi : SortDenoteInput ctx.sctx) → (denoteSort ctx.sctx ty).get h sdi → (denoteSort ctx.sctx ty).get h sdi → (denoteSort ctx.sctx ty).get h sdi)
    (ts : List (TermDenoteResult ctx)) : Option (TermDenoteResult ctx) := do
  let ft ← go ts
  return ⟨ty, h, ft⟩
where
  go (ts : List (TermDenoteResult ctx)) : Option ((tdi : TermDenoteInput ctx) → (denoteSort ctx.sctx ty).get h ⟨tdi.sΓ, tdi.hsΓ⟩) := do match ts with
    | []    => none
    | [_]   => none
    | [t₂, t₁] =>
      let ⟨ty₁, _, ft₁⟩ := t₁
      if h₁ : ty₁ = ty then
        let ⟨ty₂, _, ft₂⟩ := t₂
        if h₂ : ty₂ = ty then
          return fun (tdi : TermDenoteInput ctx) => op ⟨tdi.sΓ, tdi.hsΓ⟩ (h₂ ▸ ft₂ tdi) (h₁ ▸ ft₁ tdi)
        else
          none
      else
        none
    | t :: ts =>
      let ft ← go ts
      let ⟨ty', _, ft'⟩ := t
      if h' : ty' = ty then
        return fun (tdi : TermDenoteInput ctx) => op ⟨tdi.sΓ, tdi.hsΓ⟩ (h' ▸ ft' tdi) (ft tdi)
      else
        none

@[expose] noncomputable def chainable (ctx ty h)
    (op : (sdi : SortDenoteInput ctx.sctx) → (denoteSort ctx.sctx ty).get h sdi → (denoteSort ctx.sctx ty).get h sdi → Prop)
    (ts : List (TermDenoteResult ctx)) : Option (TermDenoteResult ctx) := do
  let t₁ :: t₂ :: ts := ts | none
  let ⟨ty₁, _, ft₁⟩ := t₁
  if h₁ : ty₁ = ty then
    let ⟨ty₂, _, ft₂⟩ := t₂
    if h₂ : ty₂ = ty then
      chainable.go ctx ty h op (fun (tdi : TermDenoteInput ctx) => op ⟨tdi.sΓ, tdi.hsΓ⟩ (h₁ ▸ ft₁ tdi) (h₂ ▸ ft₂ tdi)) (h₂ ▸ ft₂) ts
    else
      none
  else
    none

@[expose] noncomputable def chainable.go (ctx ty h)
    (op : (sdi : SortDenoteInput ctx.sctx) → (denoteSort ctx.sctx ty).get h sdi → (denoteSort ctx.sctx ty).get h sdi → Prop)
    (ft : TermDenoteInput ctx → Prop) (ft₁ : (tdi : TermDenoteInput ctx) → (denoteSort ctx.sctx ty).get h ⟨tdi.sΓ, tdi.hsΓ⟩)
    (ts : List (TermDenoteResult ctx)) : Option (TermDenoteResult ctx) := do match ts with
  | []      => return ⟨.prim .bool, rfl, ft⟩
  | t₂ :: ts =>
    let ⟨ty₂, _, ft₂⟩ := t₂
    if h₂ : ty₂ = ty then
      chainable.go ctx ty h op (fun (tdi : TermDenoteInput ctx) => (ft tdi) ∧ op ⟨tdi.sΓ, tdi.hsΓ⟩ (ft₁ tdi) (h₂ ▸ ft₂ tdi)) (h₂ ▸ ft₂) ts
    else
      none

end

/- Realize `denoteTerm`'s unfolding lemmas here, inside a proof so that they are exported:
downstream proofs that unfold `denoteTerm` then reuse them instead of each regenerating them
(several seconds). -/
private theorem denoteTerm_realize_eqns : True := by
  have := @denoteTerm.eq_def
  have := @denoteTerm.eq_1
  trivial


/-! The ground interpreters below evaluate in one fixed model, which gives integer
`div` and `mod` at a zero divisor Lean's values (`x / 0 = 0`, `x % 0 = x`). A
fact they state holds in every SMT model only where no zero divisor is reached; a
query's denotation (`denoteBoolTermFromContext`) quantifies over every choice
instead. -/

/--
Interpret a ground boolean term in the empty context.
-/
@[expose, simp] noncomputable def denoteBoolTermAux (t : Term) : Option Prop := do
  let some ⟨.prim .bool, _, fi⟩ := denoteTerm {} t | none
  pure (α := Prop) <| fi ⟨[], { h := rfl, ha := fun _ hi => nomatch hi }, ⟨[], []⟩, ⟨{ h := rfl, ha := fun _ hi => nomatch hi }, { h := rfl, ha := fun _ hi => nomatch hi }⟩,
    fun _ => 0, id⟩

/--
Interpret a ground integer term in the empty context.
-/
@[expose, simp] noncomputable def denoteIntTermAux (t : Term) : Option Int := do
  let some ⟨.prim .int, _, fi⟩ := denoteTerm {} t | none
  pure (α := Int) <| fi ⟨[], { h := rfl, ha := fun _ hi => nomatch hi }, ⟨[], []⟩, ⟨{ h := rfl, ha := fun _ hi => nomatch hi }, { h := rfl, ha := fun _ hi => nomatch hi }⟩,
    fun _ => 0, id⟩

/--
Interpret a ground bitvector term in the empty context.
-/
@[expose, simp] noncomputable def denoteBVTermAux (n : Nat) (t : Term) : Option (BitVec n) := do
  let some ⟨.prim (.bitvec m), _, fi⟩ := denoteTerm {} t | none
  if h : m = n then
    return h ▸ fi ⟨[], { h := rfl, ha := fun _ hi => nomatch hi }, ⟨[], []⟩, ⟨{ h := rfl, ha := fun _ hi => nomatch hi }, { h := rfl, ha := fun _ hi => nomatch hi }⟩,
    fun _ => 0, id⟩
  else
    none

/--
Interpret a ground string term in the empty context.
-/
@[expose, simp] noncomputable def denoteStringTermAux (t : Term) : Option Strata.SmtStr := do
  let some ⟨.prim .string, _, fi⟩ := denoteTerm {} t | none
  pure (α := Strata.SmtStr) <| fi ⟨[], { h := rfl, ha := fun _ hi => nomatch hi }, ⟨[], []⟩,
    ⟨{ h := rfl, ha := fun _ hi => nomatch hi }, { h := rfl, ha := fun _ hi => nomatch hi }⟩,
    fun _ => 0, id⟩

/--
Eliminate one uninterpreted sort binder by quantifying over all of its
semantic realizations and extending the sort environment accordingly.
-/
@[simp]
noncomputable def bindUS (uss iss) {dts} {us'} (ft' : SortDenoteInput ⟨(us' :: uss), iss, dts⟩ → Prop) :
  Option (SortDenoteInput ⟨uss, iss, dts⟩ → Prop) := do
  let sctx' : SortContext := ⟨(us' :: uss), iss, dts⟩
  let ft (tdi : SortDenoteInput ⟨uss, iss, dts⟩) :=
    set_option checkBinderAnnotations false in
    ∀ (α : mkTypeFunType us'.arity) [inst : mkNonemptyPred α],
      let us' := { us := us', usΓ := α, nonempty := inst }
      let usΓ' : USEnvironment := us' :: tdi.sΓ
      haveI hus' : usΓ'.WF sctx'.uss :=
        have h' := show _ + _ = _ + _ from tdi.hsΓ.h ▸ rfl
        have ha' := fun i hius => match i with
          | 0 => rfl
          | i + 1 =>
            have hius' := Nat.lt_of_succ_lt_succ hius
            have hiusΓ := Nat.succ_lt_succ (tdi.hsΓ.h ▸ hius')
            (List.getElem_cons_succ _ uss i hius).symm ▸ (List.getElem_cons_succ _ tdi.sΓ i hiusΓ).symm ▸ tdi.hsΓ.ha i hius'
        { h := h', ha := ha' }
      let tdi' : SortDenoteInput sctx' :=
        { sΓ := usΓ', hsΓ := hus' }
      ft' tdi'
  return ft

/--
Extend the context with an uninterpreted function and push its realisation into the denotation.
-/
@[simp]
noncomputable def bindUF {n} {args out} (ctx : Context) (ft' :
    let uf' := { id := n, args := args, out := out }
    let ufs' := uf' :: ctx.tctx.ufs
    let tctx' := { ufs := ufs', vs := ctx.tctx.vs }
    TermDenoteInput ⟨ctx.sctx, tctx'⟩ → Prop) :
  Option (TermDenoteInput ctx → Prop) := do
  if hTys : (denoteFunSort ctx.sctx args out).isSome then
    let uf' := { id := n, args := args, out := out }
    let ufs' := uf' :: ctx.tctx.ufs
    let tctx' : TermContext := { ufs := ufs', vs := ctx.tctx.vs }
    let ft (tdi : TermDenoteInput ctx) :=
      ∀ f : (denoteFunSort ctx.sctx args out).get hTys ⟨tdi.sΓ, tdi.hsΓ⟩,
        let uf' := { uf := uf', h := hTys, ufΓ := f }
        let ufΓ' : UFEnvironment ⟨tdi.sΓ, tdi.hsΓ⟩ := uf' :: tdi.tΓ.ufs
        haveI huf' : ufΓ'.WF ufs' :=
          have h' := show _ + _ = _ + _ from tdi.htΓ.huf.h ▸ rfl
          have ha' := fun i hiufs => match i with
            | 0 => rfl
            | i + 1 =>
              have hiufs' := Nat.lt_of_succ_lt_succ hiufs
              have hiufΓ := Nat.succ_lt_succ (tdi.htΓ.huf.h ▸ hiufs')
              (List.getElem_cons_succ _ ctx.tctx.ufs i hiufs).symm ▸ (List.getElem_cons_succ _ tdi.tΓ.ufs i hiufΓ).symm ▸ tdi.htΓ.huf.ha i hiufs'
          { h := h', ha := ha' }
        let tdi' : TermDenoteInput ⟨ctx.sctx, tctx'⟩ :=
          { sΓ := tdi.sΓ, hsΓ := tdi.hsΓ, tΓ := { ufs := ufΓ', vs := tdi.tΓ.vs }, htΓ := { hv := tdi.htΓ.hv, huf := huf' },
            divByZero := tdi.divByZero, modByZero := tdi.modByZero }
        ft' tdi'
    return ft
  else
    none

/--
Lambda-lift one IF-body argument binder into an arrow in the resulting function.
-/
@[simp]
noncomputable def bindIFVar (ctx : Context) {hTys hTyTys} :
    let tctx := { ufs := ctx.tctx.ufs, vs := ctx.tctx.vs }
    let v' := { id := n, ty := ty }
    let vs' := v' :: ctx.tctx.vs
    let tctx' := { ufs := ctx.tctx.ufs, vs := vs' }
    ((tdi : TermDenoteInput ⟨ctx.sctx, tctx'⟩) → (denoteFunSort ctx.sctx (vs.map (·.ty)) out).get hTys ⟨tdi.sΓ, tdi.hsΓ⟩) →
    (tdi : TermDenoteInput ⟨ctx.sctx, tctx⟩) → (denoteFunSort ctx.sctx ((v' :: vs).map (·.ty)) out).get hTyTys ⟨tdi.sΓ, tdi.hsΓ⟩ :=
  let tctx := { ufs := ctx.tctx.ufs, vs := ctx.tctx.vs }
  let v' := { id := n, ty := ty }
  let vs' := v' :: ctx.tctx.vs
  let tctx' : TermContext := { ufs := ctx.tctx.ufs, vs := vs' }
  have hTy := (denoteFunSortCons_isSome hTyTys).left
  fun ft' (tdi : TermDenoteInput ⟨ctx.sctx, tctx⟩) =>
    arrow_of_denoteFunSortCons_isSome hTyTys ▸
    fun (x : (denoteSort ctx.sctx v'.ty).get hTy ⟨tdi.sΓ, tdi.hsΓ⟩) =>
      let v' := { var := v', h := hTy, varΓ := x }
      let vΓ' : TermVarEnvironment ⟨tdi.sΓ, tdi.hsΓ⟩ := v' :: tdi.tΓ.vs
      have hv' : vΓ'.WF vs' :=
        have h' := show _ + _ = _ + _ from tdi.htΓ.hv.h ▸ rfl
        have ha' := fun i hivs => match i with
          | 0 => rfl
          | i + 1 =>
            have hivs' := Nat.lt_of_succ_lt_succ hivs
            have hivΓ := Nat.succ_lt_succ (tdi.htΓ.hv.h ▸ hivs')
            (List.getElem_cons_succ _ ctx.tctx.vs i hivs).symm ▸ (List.getElem_cons_succ _ tdi.tΓ.vs i hivΓ).symm ▸ tdi.htΓ.hv.ha i hivs'
        { h := h', ha := ha' }
      let tdi' : TermDenoteInput ⟨ctx.sctx, tctx'⟩ :=
        { sΓ := tdi.sΓ, hsΓ := tdi.hsΓ, tΓ := { ufs := tdi.tΓ.ufs, vs := vΓ' }, htΓ := { hv := hv', huf := tdi.htΓ.huf },
          divByZero := tdi.divByZero, modByZero := tdi.modByZero }
      ft' tdi'

/--
Turn a denoted IF body (under its argument binders) into a denoted function.
-/
noncomputable def buildIFBody (ctx : Context) (vs : List TermVar) {out} {hTys hTy}
    (bodyFt : (tdi : TermDenoteInput { sctx := ctx.sctx, tctx := { vs := vs.reverse ++ ctx.tctx.vs, ufs := ctx.tctx.ufs } }) →
              (denoteSort ctx.sctx out).get hTy ⟨tdi.sΓ, tdi.hsΓ⟩)
    (tdi : TermDenoteInput ctx)
    : (denoteFunSort ctx.sctx (vs.map (·.ty)) out).get hTys ⟨tdi.sΓ, tdi.hsΓ⟩ :=
    match vs with
    | [] => bodyFt tdi
    | { id := n, ty := ty } :: vs =>
      have hTys' := (denoteFunSortCons_isSome hTys).right
      letI ctx' : Context := { sctx := ctx.sctx, tctx := { vs := { id := n, ty := ty } :: ctx.tctx.vs, ufs := ctx.tctx.ufs } }
      have hvs : ({ id := n, ty := ty } :: vs).reverse ++ ctx.tctx.vs = vs.reverse ++ ctx'.tctx.vs :=
        List.reverse_cons ▸ List.append_assoc _ _ _ ▸ rfl
      let ft' := buildIFBody ctx' vs (hTys := hTys') (hvs ▸ bodyFt)
      bindIFVar ctx ft' tdi

/--
Eliminate one interpreted-function declaration from the term context.

`ft'` expects a context where the function symbol `(n : args -> out)` is
available in `tctx.ufs`. This combinator constructs the semantic function by
denoting `body`, pushes that interpretation into the environment, and returns a
proposition over the original (smaller) context.
-/
@[simp]
noncomputable def bindIF (iF : IF) (ctx : Context) (ft' :
    let uf' := iF.toUF
    let ufs' := uf' :: ctx.tctx.ufs
    let tctx' := { ufs := ufs', vs := ctx.tctx.vs }
    TermDenoteInput ⟨ctx.sctx, tctx'⟩ → Prop) :
  Option (TermDenoteInput ctx → Prop) := do
  let uf' := iF.toUF
  if hTys : (denoteFunSort ctx.sctx uf'.args uf'.out).isSome then
    let bodyCtx : Context := { sctx := ctx.sctx, tctx := { vs := iF.args.reverse ++ ctx.tctx.vs, ufs := ctx.tctx.ufs } }
    let ⟨bodyTy, _, bodyFt⟩ ← denoteTerm bodyCtx iF.body
    if hBodyOut : bodyTy = uf'.out then
      let ufs' := uf' :: ctx.tctx.ufs
      let tctx' : TermContext := { ufs := ufs', vs := ctx.tctx.vs }
      let ft (tdi : TermDenoteInput ctx) :=
        have hBodyOut : denoteSort ctx.sctx uf'.out = denoteSort ctx.sctx bodyTy := hBodyOut ▸ rfl
        let f : (denoteFunSort ctx.sctx uf'.args uf'.out).get hTys ⟨tdi.sΓ, tdi.hsΓ⟩ :=
          buildIFBody ctx iF.args (hTy := denoteSortOut_isSome_of_denoteFunSort_isSome hTys) (Option.get_congr hBodyOut ▸ bodyFt) tdi
        let uf' := { uf := uf', h := hTys, ufΓ := f }
        let ufΓ' : UFEnvironment ⟨tdi.sΓ, tdi.hsΓ⟩ := uf' :: tdi.tΓ.ufs
        haveI huf' : ufΓ'.WF ufs' :=
          have h' := show _ + _ = _ + _ from tdi.htΓ.huf.h ▸ rfl
          have ha' := fun i hiufs => match i with
            | 0 => rfl
            | i + 1 =>
              have hiufs' := Nat.lt_of_succ_lt_succ hiufs
              have hiufΓ := Nat.succ_lt_succ (tdi.htΓ.huf.h ▸ hiufs')
              (List.getElem_cons_succ _ ctx.tctx.ufs i hiufs).symm ▸ (List.getElem_cons_succ _ tdi.tΓ.ufs i hiufΓ).symm ▸ tdi.htΓ.huf.ha i hiufs'
          { h := h', ha := ha' }
        let tdi' : TermDenoteInput ⟨ctx.sctx, tctx'⟩ :=
          { sΓ := tdi.sΓ, hsΓ := tdi.hsΓ, tΓ := { ufs := ufΓ', vs := tdi.tΓ.vs }, htΓ := { hv := tdi.htΓ.hv, huf := huf' },
            divByZero := tdi.divByZero, modByZero := tdi.modByZero }
        ft' tdi'
      return ft
    else
      none
  else
    none

-- The helpers of `denoteBoolTermFromContext` are top-level definitions rather
-- than `where` clauses, which are private in the module system, so that
-- `Strata.SMT.DenoteProps` can state lemmas about them.

/--
Eliminate all uninterpreted sort binders by repeatedly applying `bindUS`.
-/
@[simp]
noncomputable def denoteBoolTermFromContext.bindUSs (uss : USContext) (iss : ISContext)
    {dts : DT.Decls} (ft' : SortDenoteInput ⟨uss, iss, dts⟩ → Prop) :
    Option (SortDenoteInput ⟨[], iss, dts⟩ → Prop) :=
  do match (dependent := true) uss with
  | [] => return ft'
  | _ :: uss =>
    let ft ← bindUS uss iss ft'
    bindUSs uss iss ft

/--
Eliminate interpreted-sort aliases. They are already substituted, so this
step only reindexes the context shape.
-/
@[simp]
noncomputable def denoteBoolTermFromContext.bindISs (uss : USContext) (iss : ISContext)
    {dts : DT.Decls} (ft' : SortDenoteInput ⟨uss, iss, dts⟩ → Prop) :
    Option (SortDenoteInput ⟨uss, [], dts⟩ → Prop) :=
  return fun (tdi : SortDenoteInput ⟨uss, [], dts⟩) => ft' ⟨tdi.sΓ, tdi.hsΓ⟩

/--
Eliminate all uninterpreted-function binders by repeatedly applying `bindUF`.
-/
@[simp]
noncomputable def denoteBoolTermFromContext.bindUFs (sctx : SortContext) (vs : TermVarContext)
    (ufs : UFContext) (ft' : TermDenoteInput ⟨sctx, ⟨vs, ufs⟩⟩ → Prop) :
    Option (TermDenoteInput ⟨sctx, ⟨vs, []⟩⟩ → Prop) :=
  do match (dependent := true) ufs with
  | [] => return ft'
  | _ :: ufs =>
    let ft ← bindUF { sctx, tctx := { vs, ufs } } ft'
    bindUFs sctx vs ufs ft

/--
Eliminate all interpreted-function declarations by repeatedly applying `bindIF`.
-/
@[simp]
noncomputable def denoteBoolTermFromContext.bindIFs (sctx : SortContext) (vs : TermVarContext)
    (ufs : UFContext) (ifs : List IF) (ft' : TermDenoteInput ⟨sctx, ⟨vs, ifs.map IF.toUF ++ ufs⟩⟩ → Prop) :
    Option (TermDenoteInput ⟨sctx, ⟨vs, ufs⟩⟩ → Prop) :=
  do match (dependent := true) ifs with
  | [] => return ft'
  | iF :: ifs =>
    let ft ← bindIF iF { sctx, tctx := { vs := vs, ufs := ifs.map IF.toUF ++ ufs } } ft'
    bindIFs sctx vs ufs ifs ft

/--
Close the term environment of a query's denotation `ft`: no variables or
uninterpreted functions remain. SMT-LIB leaves integer `div` and `mod` by zero
unspecified, so this quantifies over their values at a zero divisor. The
quantifiers enclose the whole query, as in an SMT model: every occurrence of
`x div 0` in it has the same value, and nothing else is known about that value.
A query that uses neither denotes a proposition whose body ignores them.
-/
@[expose] def denoteBoolTermFromContext.closeTermEnv {sctx : SortContext}
    (ft : TermDenoteInput ⟨sctx, ⟨[], []⟩⟩ → Prop) (sdi : SortDenoteInput sctx) : Prop :=
  let tΓ : TermEnvironment sdi := { vs := {}, ufs := {} }
  let htΓ : tΓ.WF { vs := {}, ufs := {} } :=
    { hv := { h := rfl, ha := fun _ hi => nomatch hi },
      huf := { h := rfl, ha := fun _ hi => nomatch hi } }
  ∀ (divByZero modByZero : Int → Int),
    ft { sΓ := sdi.sΓ, hsΓ := sdi.hsΓ, tΓ, htΓ, divByZero, modByZero }

/--
Interpret a closed boolean term under SMT declarations.

`denoteTerm` is context-parametric: it interprets a term relative to explicit
sort/term contexts and semantic environments. This function "closes" that
interpretation by successively eliminating context binders (`IF`, `UF`, sort
aliases, uninterpreted sorts) and then evaluating in the empty environment.

It is boolean-specific because SMT queries denote propositions.
-/
@[simp]
noncomputable def denoteBoolTermFromContext
    (uss : USContext) (iss : ISContext) (ufs : UFContext) (ifs : List IF) (t : Term)
    (dts : DT.Decls := []) := do
  let ufs := if iss.isEmpty then ufs else ufs.map (substituteUFIS iss)
  let ifs := if iss.isEmpty then ifs else ifs.map (substituteIFIS iss)
  let t := substituteTermIS iss t
  let ⟨.prim .bool, _, ft⟩ ← denoteTerm ⟨⟨uss, iss, dts⟩, ⟨{}, ifs.map IF.toUF ++ ufs⟩⟩ t | none
  let ft ← denoteBoolTermFromContext.bindIFs ⟨uss, iss, dts⟩ {} ufs ifs ft
  let ft ← denoteBoolTermFromContext.bindUFs ⟨uss, iss, dts⟩ {} ufs ft
  let ft ← denoteBoolTermFromContext.bindISs uss iss
    (denoteBoolTermFromContext.closeTermEnv ft)
  let ft ← denoteBoolTermFromContext.bindUSs uss [] ft
  let sΓ : SortEnvironment := {}
  let hsΓ : sΓ.WF {} := { h := rfl, ha := fun _ hi => nomatch hi }
  return PLift.up (ft { sΓ, hsΓ })

/-- Resolve sort synonyms against the ones defined before them (top-level rather
than a `where` helper so that it can be exposed). -/
@[expose] def mkISContext.go (isctx : ISContext) : Map String TermType → ISContext
  | [] => isctx
  | (n, ty) :: iss => go ((n, substituteIS isctx ty) :: isctx) iss

@[expose] def mkISContext (iss : Map String TermType) : ISContext :=
  mkISContext.go {} iss

/-- One uninterpreted function per selector, `<sel>$unspec`, giving the selector's
value on the constructors it does not belong to; `denoteTerm` applies it there. -/
def dtUnspecUFs (ds : DT.Decls) : List UF :=
  ds.flatMap fun (d, cs) => cs.flatMap fun c => c.args.map fun (sel, fty) =>
    { id := sel ++ "$unspec", args := [.constr d []], out := fty }

/-- Do the declarations introduce each name once, as SMT-LIB requires? No datatype is
declared twice, or under the name of an uninterpreted sort or of a sort alias; no
constructor and no selector is declared twice. A lookup takes the first declaration of
a name, so a repeated name would leave a declaration unused. -/
def dtNamesDistinct (sctx : SortContext) : Bool :=
  decide (sctx.dts.map (·.1)).Nodup &&
  decide (sctx.dts.flatMap fun (_, cs) => cs.map (·.name)).Nodup &&
  decide (sctx.dts.flatMap fun (_, cs) => cs.flatMap fun c => c.args.map (·.1)).Nodup &&
  sctx.dts.all fun (d, _) => !sctx.uss.any (·.name == d) && (sctx.iss.find? d).isNone

/-- Are the field sorts of these datatypes ones the carrier can hold: primitive sorts
that denote, and declared datatype sorts? -/
def dtFieldsDenotable (sctx : SortContext) : Bool :=
  sctx.dts.all fun (_, cs) => cs.all fun c => c.args.all fun (_, t) => dtArgSortOK sctx t

/-- The datatypes shown inhabited in `n` rounds: a constructor whose fields are all
primitive or already inhabited datatypes gives a value. -/
def dtInhabited (sctx : SortContext) : Nat → List String
  | 0 => []
  | n + 1 =>
    let acc := dtInhabited sctx n
    sctx.dts.filterMap fun (d, cs) =>
      if cs.any (fun c => c.args.all fun (_, t) =>
          match t with
          | .prim _ => true
          | .constr d' [] => acc.contains d'
          | _ => false) then some d else none

/-- Every declared datatype has a value, so no carrier is empty: an empty carrier would
make a universally quantified goal over it vacuous. -/
def dtAllInhabited (sctx : SortContext) : Bool :=
  let inh := dtInhabited sctx (sctx.dts.length + 1)
  sctx.dts.all fun (d, _) => inh.contains d

/-- The checks `denoteQuery` runs on the datatype declarations before it denotes a term:
each name declared once (`dtNamesDistinct`), fields the carrier can hold
(`dtFieldsDenotable`), no empty carrier (`dtAllInhabited`), and no function of the
query, declared or defined, under the name of a selector's unspecified value
(`dtUnspecUFs`). A function under that name would be found in place of the value the
denotation quantifies over. -/
def dtDeclsOK (sctx : SortContext) (fnNames : List String) : Bool :=
  dtNamesDistinct sctx && dtFieldsDenotable sctx && dtAllInhabited sctx &&
  !(dtUnspecUFs sctx.dts).any fun u => fnNames.contains u.id

/-- Field sorts with the type aliases substituted, as the terms are. -/
def dtSubstituteIS (iss : ISContext) (ds : DT.Decls) : DT.Decls :=
  ds.map fun (d, cs) => (d, cs.map fun c => { c with args := c.args.map fun (s, t) => (s, substituteIS iss t) })

/--
Interpret an SMT query by universally quantifying assumptions and returning the semantic proposition.
-/
@[simp]
noncomputable def denoteQuery (ctx : Core.SMT.Context) (assums : List Term) (conc : Term)
    (dts? : Option DT.Decls := none) : Option Prop := do
  -- The datatypes the query uses; parametric ones have no denotation yet. A caller that
  -- holds them as a plain list (one that must reduce in the kernel) passes `dts?`; like
  -- `ctx.sorts` and `ctx.ufs`, that list is part of what the caller is trusted to state
  -- faithfully, and it goes through the same checks as the context's own.
  -- With no datatype in use the answer is given here, without consulting the registry,
  -- which the kernel cannot reduce.
  let dts ← match dts? with
    | some dts => some dts
    | none => if ctx.seenDatatypes.isEmpty then some [] else ctx.denotedDatatypes
  let stmt := assums.foldr (.app .implies [·, ·] (.prim .bool)) conc
  let t := ctx.axms.toList.foldr (.app .implies [·, ·] (.prim .bool)) stmt
  let uss := ctx.sorts.toList.reverse
  let iss := (mkISContext ctx.tySubst).reverse
  let dts := dtSubstituteIS iss dts
  let sctx : SortContext := ⟨uss, iss, dts⟩
  if !dtDeclsOK sctx (ctx.ufs.toList.map (·.id) ++ ctx.ifs.toList.map (·.id)) then none
  let ufs := dtUnspecUFs dts ++ ctx.ufs.toList.reverse
  let ifs := ctx.ifs.toList.reverse
  (denoteBoolTermFromContext uss iss ufs ifs t dts).map PLift.down
