/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

module

public import Strata.Languages.SMT.Factory
import all Strata.Languages.SMT.Factory
public import Strata.Languages.SMT.DenoteTyped
import all Strata.Languages.SMT.DenoteTyped
public import Strata.Languages.SMT.DenoteTypedProps
import all Strata.Languages.SMT.DenoteTypedProps

/-!
# `SMTQuery`: definition, typing, and denotation for an SMT query

The `SMTQuery` record models an SMT query as the production pipeline's SMT emitter groups it (sorts,
datatypes, function declarations/definitions, function axioms, variable declarations/definitions,
assumptions, goal). This file gives its typing (via `Term.typeCheck`), its order-aware well-formedness
`SMTQuery.WF`, and its denotation in terms of (un)satisfiability (`checkSat` / `UnsatWithNegObl`, via
`Term.denoteTyped`). In emission order, every `define-fun` body type-checks against only the context
accumulated up to it (prior declarations + earlier definitions + its own params, no forward references)
and every assertion placed after the declarations and definitions type-checks against the full symbol context.

Scope: the well-formedness judgments type-check terms against the query's sort context `q.uss`, its
declared sorts followed by the sorts of its datatypes (each by name and number of type parameters),
and against its datatypes `q.datatypes`, so a term may use an uninterpreted sort the query declares
(with its name and arity), a datatype's sort, and the constructors, testers and selectors of its
datatypes, at any instance (`Term.typeCheck`, module `Strata.Languages.SMT.DenoteTyped`). The
datatype declarations themselves must have distinct names, none of them a declared sort's or
`Array`, distinct constructor names and selector names within each datatype, and a value of each
datatype that its constructors build (`DatatypesWF`), and in a query that has datatypes no declared
or defined function may have a name reserved for a datatype operator (`SMTQuery.WF.no_datatype_op`).
The denotation reads no sort declaration: `Array` with two arguments is the array theory's sort, and
every other sort constructor, a datatype's included, is interpreted by `σ`.

A datatype operator denotes the interpretation's function at a name reserved for it
(`datatypeOpUF`), so the denotation alone does not make it a constructor, tester or selector. The
laws that do are hypotheses of the entailment and conjuncts of the satisfiability of a query
(`DatatypeLaws`), for every datatype and every instance of its type parameters: disjointness and
injectivity of the constructors, induction over each mutual block, a tester holds exactly of the
values its constructor builds, and a selector applied to a value its own constructor builds gives
the field. A selector applied to a value of another constructor is left to the interpretation, as
SMT-LIB leaves it unspecified. Disjointness, injectivity and induction are the laws Core's semantics
assumes of its constructors (`Lambda.ConstrInterpConsistent`), with induction here one law for each
mutual block and instance where Core has one principle over all datatypes (`BlockInduction`); the
tester and selector laws are SMT-LIB's.

Key definitions: `SMTQuery.WF`, `DatatypeLaws`, `SMTQuery.checkSat`, `SMTQuery.UnsatWithNegObl` /
`UnsatWithObl`, `SMTQuery.EntailsObl` / `EntailsNegObl`. Key results: `SMTQuery.WF.fsTypeCheck`,
`SMTQuery.WF.assertOrLitTypeCheck`, `IFsWF_filter`.
-/

open Strata.SMT Std

namespace Strata.SMT.DenoteTyped

/-- The query record. -/
public structure SMTQuery where
  /-- Uninterpreted sorts (`declare-sort`). -/
  sorts : List Strata.SMT.Sort
  /-- User datatype declarations (`declare-datatype[s]`), in topological/mutual-block order. Emitted
      after `sorts`, since datatype constructors may reference the declared sorts. -/
  datatypes : List (List (String × List String × List RConstructor))
  /-- Uninterpreted functions (`declare-fun`). -/
  fnDecls : List UF
  /-- Interpreted functions (`define-fun`). -/
  fnDefs : List IF
  /-- Function axioms. -/
  fnAxioms : List Term
  /-- Variable declarations (`declare-fun`). -/
  varDecls : List UF
  /-- Variable definitions (nullary `define-fun`). -/
  varDefs : List IF
  /-- Assumptions (including `distinct` terms). These are not fundamentally different from `obl`: both
      are emitted as `(assert <t>)`. `obl` is carried separately only because the last term is frequently
      negated before the satisfiability check; this file provides `UnsatWithNegObl` / `UnsatWithObl` as
      helpers for that case. -/
  assumptions : List Term
  /-- The goal term. -/
  obl : Term
  deriving Inhabited

/-! ## Projections: UF context, define-fun preamble, persistent asserts -/

/-- The `define-fun` preamble: interpreted functions followed by variable definitions. -/
def SMTQuery.fs (q : SMTQuery) : List IF := q.fnDefs ++ q.varDefs

/-- The full UF context: all declared and defined functions, in emission order
    (`fnDecls`, `fnDefs`, `varDecls`, `varDefs`). -/
def SMTQuery.ufs (q : SMTQuery) : UFCtx :=
  q.fnDecls ++ q.fnDefs.map IF.toUF ++ q.varDecls ++ q.varDefs.map IF.toUF

/-- The persistent assertions: function axioms followed by assumptions. -/
def SMTQuery.asserts (q : SMTQuery) : List Term := q.fnAxioms ++ q.assumptions

/-- The sorts of the datatypes `dts`, each by its name and number of type parameters. -/
def datatypeSorts (dts : DatatypeCtx) : USCtx :=
  dts.flatten.map fun d => ⟨d.1, d.2.1.length⟩

/-- The sort context of the query: its declared sorts, then the sorts of its datatypes. -/
def SMTQuery.uss (q : SMTQuery) : USCtx := q.sorts ++ datatypeSorts q.datatypes

/-! ## UF-context hygiene and lookup -/

/-- SMT symbol names are distinct, and none collides with a reserved `$__bv{n}` binder id. -/
structure UFCtxWF (ufs : UFCtx) : Prop where
  uf_nodup : (ufs.map (·.id)).Nodup
  no_reserved : ∀ n : Nat, s!"$__bv{n}" ∉ ufs.map (·.id)

/-- The datatypes of `dts` that have a value their constructors build, found in rounds as Core's
    type factory finds them: a datatype is found when one of its constructors has fields whose
    sorts name no datatype of `dts` but those found before (a sort that is not a datatype of `dts`
    has a value, as every SMT sort has; the datatype's own type parameters name none, whatever
    their names: they are replaced by `Bool` first). One round finds at least one more datatype
    until none is left to find, so one round for each datatype and one more suffice. -/
def inhabitedDatatypes (dts : DatatypeCtx) : List String :=
  let all := dts.flatten
  let names := all.map (·.1)
  let hasValue (found : List String) (ty : TermType) : Bool :=
    (TermType.sortNames ty).all fun n => !names.contains n || found.contains n
  let round (found : List String) : List String :=
    all.foldl (fun found d =>
      if found.contains d.1 then found
      else if d.2.2.any (·.args.all fun (_, ty) =>
          hasValue found (TermType.substParams d.2.1 (d.2.1.map fun _ => .bool) ty)) then
        found ++ [d.1]
      else found) found
  (List.range (all.length + 1)).foldl (fun found _ => round found) []

/-- The datatype declarations of a query are well formed: their names are distinct, none is the
    name of a declared sort of `sorts` or `Array`, within each datatype the constructor names are
    distinct and the selector names (of all its constructors' fields) are distinct, and every
    datatype has a value its constructors build (`inhabitedDatatypes`). SMT-LIB requires all of
    these; without them the datatype laws (`DatatypeLaws`) can contradict each other, and a
    datatype without such a value (`Foo := Mk (x : Foo)`) leaves them without a model at all, so
    that the query would entail every goal. Also, every primitive sort in a field's sort is one
    the semantics denotes (`TermType.basePrims`): `TermType.denoteTyped` reads `Real` as `Unit`, so
    the laws of `R := MkR (r : Real)` would say that `R` has one value. -/
structure DatatypesWF (sorts : USCtx) (dts : DatatypeCtx) : Prop where
  names_nodup : (dts.flatten.map (·.1)).Nodup
  not_declared : ∀ d ∈ dts.flatten, ∀ s ∈ sorts, s.name ≠ d.1
  not_array : ∀ d ∈ dts.flatten, d.1 ≠ "Array"
  constructors_nodup : ∀ d ∈ dts.flatten, (d.2.2.map (·.name)).Nodup
  selectors_nodup : ∀ d ∈ dts.flatten, ((d.2.2.flatMap (·.args)).map (·.1)).Nodup
  inhabited : ∀ d ∈ dts.flatten, d.1 ∈ inhabitedDatatypes dts
  fields_base : ∀ d ∈ dts.flatten, ∀ c ∈ d.2.2, ∀ f ∈ c.args, TermType.basePrims f.2 = true

/-- Look up a UF signature in `ufs` by its printed name (`id`). -/
def lookupUF (ufs : UFCtx) (name : String) : Option UF :=
  ufs.find? (·.id == name)

/-! ## Order-aware well-formedness (SMT-LIB emission faithfulness) -/

/-- Well-formedness of a single `define-fun` at sort context `uss`, datatypes `dts` and UF context
    `ufs`: its body type-checks to its declared output `f.out` under `ufs` extended with its formal
    parameters `f.args`. -/
def IF.WF (uss : USCtx) (dts : DatatypeCtx) (ufs : UFCtx) (f : IF) : Prop :=
  Term.typeCheck ⟨uss, ufs, f.args, dts⟩ f.body = .ok f.out

/-- Well-formedness of a `define-fun` preamble: each function is `IF.WF` against the context accumulated
    so far (prior declarations and earlier definitions) plus its own parameters, so there are no forward
    references. -/
inductive IFsWF (uss : USCtx) (dts : DatatypeCtx) : UFCtx → List IF → Prop where
  | nil {ufs} : IFsWF uss dts ufs []
  | cons {ufs f rest} :
      IF.WF uss dts ufs f →
      IFsWF uss dts (ufs ++ [f.toUF]) rest →
      IFsWF uss dts ufs (f :: rest)

/-- Well-formedness of an `SMTQuery`: a non-shadowing UF context (`ufsWF`), an order-well-typed
    `define-fun` preamble with no forward references (`fnDefsWF`, `varDefsWF`), every assertion and
    the goal type-checking to `bool` against the full context (`assertsWF`, `oblWF`), and
    well-formed datatype declarations (`datatypesWF`). Every judgment type-checks against the
    query's sort context `q.uss` (its declared sorts and its datatypes' sorts) and its datatypes
    `q.datatypes`. -/
structure SMTQuery.WF (q : SMTQuery) : Prop where
  /-- All declared/defined names are distinct and avoid the reserved binder prefix. -/
  ufsWF : UFCtxWF q.ufs
  /-- Each `fnDef` body type-checks against `fnDecls` and strictly-earlier `fnDefs`. -/
  fnDefsWF : IFsWF q.uss q.datatypes q.fnDecls q.fnDefs
  /-- Each `varDef` body type-checks against `fnDecls`, all `fnDefs`, `varDecls`, and strictly-earlier
      `varDefs`. -/
  varDefsWF : IFsWF q.uss q.datatypes (q.fnDecls ++ q.fnDefs.map IF.toUF ++ q.varDecls) q.varDefs
  /-- Every persistent assertion type-checks to `bool` against the full context `q.ufs`. -/
  assertsWF : ∀ t ∈ q.asserts, Term.typeCheck ⟨q.uss, q.ufs, [], q.datatypes⟩ t = .ok .bool
  /-- The goal type-checks to `bool` against the full context `q.ufs`. -/
  oblWF : Term.typeCheck ⟨q.uss, q.ufs, [], q.datatypes⟩ q.obl = .ok .bool
  /-- The datatype declarations are well formed. -/
  datatypesWF : DatatypesWF q.sorts q.datatypes
  /-- In a query that has datatypes, no declared or defined function has a name reserved for a
      datatype operator (`datatypeOpId`), so that the interpretation of the functions gives each
      operator a meaning of its own. A query without datatypes has no such name to keep free. -/
  no_datatype_op : q.datatypes ≠ [] →
    ∀ (k : Op.DatatypeFuncs) (n : String), datatypeOpId k n ∉ q.ufs.map (·.id)

/-! ## Typing at the full context -/

/-- Each function in an `IFsWF uss dts ufsBase fs` type-checks at the full context
    `ufsBase ++ fs.map IF.toUF`. -/
private theorem IFsWF.mem_wf {uss : USCtx} {dts : DatatypeCtx} {ufsBase : UFCtx} {fs : List IF}
    (h : IFsWF uss dts ufsBase fs) :
    ∀ f ∈ fs, IF.WF uss dts (ufsBase ++ fs.map IF.toUF) f := by
  induction h with
  | nil => intro f hf; simp at hf
  | @cons ufs f rest hf _ ih =>
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · unfold IF.WF at hf ⊢
        exact typeCheck_ufs_mono_append hf
      · have hih := ih g hg
        unfold IF.WF at hih ⊢
        simpa only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append] using hih

/-- Every function applied in `t` (in a subterm, `SubTerm`) is in `N`. -/
def FunsIn (N : Std.HashSet UF) (t : Term) : Prop :=
  ∀ s, SubTerm s t → ∀ uf args rty, s = .app (.core (.uf uf)) args rty → N.contains uf = true

/-- When every function `t` applies is in `N`, every one is in each set that contains `N`. -/
theorem FunsIn.mono {N N' : Std.HashSet UF} {t : Term}
    (hsub : ∀ x, N.contains x = true → N'.contains x = true) (h : FunsIn N t) : FunsIn N' t :=
  fun s hs uf args rty e => hsub uf (h s hs uf args rty e)

/-- Keeping only the definitions whose signature is in `N` keeps a `define-fun` preamble well
formed, against a base context `ufs'` that has every function of `ufs` in `N`, when every kept body
applies only functions in `N` and the sorts checked in it stay well formed. -/
theorem IFsWF_filter {uss uss' : USCtx} {dts : DatatypeCtx} {N : Std.HashSet UF} {ufs : UFCtx}
    {fs : List IF} (h : IFsWF uss dts ufs fs) :
    ∀ (ufs' : UFCtx), (∀ u ∈ ufs, N.contains u = true → u ∈ ufs') →
    (∀ f ∈ fs, N.contains f.toUF = true → FunsIn N f.body ∧
      (∀ s, SubTerm s f.body → ∀ ty, checkedSort s ty →
        TermType.WFSort uss ty = true → TermType.WFSort uss' ty = true)) →
    IFsWF uss' dts ufs' (fs.filter fun f => N.contains f.toUF) := by
  induction h with
  | nil => intro _ _ _; exact IFsWF.nil
  | @cons ufs f rest hf _ ih =>
    intro ufs' hbase hbody
    by_cases hN : N.contains f.toUF = true
    · rw [List.filter_cons_of_pos (p := fun f : IF => N.contains f.toUF) hN]
      obtain ⟨hfun, hsort⟩ := hbody f List.mem_cons_self hN
      refine IFsWF.cons ?_ (ih (ufs' ++ [f.toUF]) ?_
        (fun g hg => hbody g (List.mem_cons_of_mem _ hg)))
      · exact typeCheck_restrict (ufs := ufs) f.args f.body f.out
          (fun s hs uf args rty e hmem => hbase uf hmem (hfun s hs uf args rty e)) hsort hf
      · intro u hu hNu
        rcases List.mem_append.mp hu with hu | hu
        · exact List.mem_append_left _ (hbase u hu hNu)
        · exact List.mem_append_right _ hu
    · rw [List.filter_cons_of_neg (p := fun f : IF => N.contains f.toUF) hN]
      refine ih ufs' ?_ (fun g hg => hbody g (List.mem_cons_of_mem _ hg))
      intro u hu hNu
      rcases List.mem_append.mp hu with hu | hu
      · exact hbase u hu hNu
      · rw [List.mem_singleton] at hu; subst hu; exact absurd hNu hN

/-- Every `define-fun` in `q.fs` type-checks at the full context `q.ufs`. -/
theorem SMTQuery.WF.fsTypeCheck {q : SMTQuery} (hwf : SMTQuery.WF q) :
    ∀ f ∈ q.fs, IF.WF q.uss q.datatypes q.ufs f := by
  intro f hf
  rw [SMTQuery.fs, List.mem_append] at hf
  rcases hf with hf | hf
  · have h1 := hwf.fnDefsWF.mem_wf f hf
    unfold IF.WF at h1 ⊢
    have h2 := typeCheck_ufs_mono_append (tail := q.varDecls ++ q.varDefs.map IF.toUF) h1
    simpa only [SMTQuery.ufs, List.append_assoc] using h2
  · have h1 := hwf.varDefsWF.mem_wf f hf
    unfold IF.WF at h1 ⊢
    simpa only [SMTQuery.ufs, List.append_assoc] using h1

/-- Typing of any assertion OR trailing literal, at the full `q.ufs`. -/
theorem SMTQuery.WF.assertOrLitTypeCheck {q : SMTQuery} (hwf : SMTQuery.WF q) {lits : List Term}
    (hlits : ∀ t ∈ lits, Term.typeCheck ⟨q.uss, q.ufs, [], q.datatypes⟩ t = .ok .bool)
    {t : Term} (ht : t ∈ q.asserts ++ lits) :
    Term.typeCheck ⟨q.uss, q.ufs, [], q.datatypes⟩ t = .ok .bool := by
  rcases List.mem_append.mp ht with h | h
  · exact hwf.assertsWF t h
  · exact hlits t h

/-- The negated goal `¬obl` type-checks to `bool` at the full context `q.ufs`. -/
theorem SMTQuery.WF.notOblTypeCheck {q : SMTQuery} (hwf : SMTQuery.WF q) :
    Term.typeCheck ⟨q.uss, q.ufs, [], q.datatypes⟩ (Term.app (.core .not) [q.obl] .bool)
      = .ok .bool := by
  simp [Term.typeCheck, hwf.oblWF, bind, Except.bind]

/-! ## The datatype laws -/

section DatatypeLaws

variable {σ : SortInterp} {𝒜 : ArrayTheory}

/-- The sorts of the fields of the constructor `c` of a datatype with type parameters `ps`, at the
    instance `θ` (`TermType.substParams`). -/
def fieldSorts (ps : List String) (θ : List TermType) (c : RConstructor) : List TermType :=
  c.args.map (TermType.substParams ps θ ·.2)

/-- The value of the constructor `c` of the datatype `d` at the instance `θ`, applied to values of
    the sorts `fts` of its fields: the interpretation's function at the constructor's reserved name
    and sort signature (`datatypeOpUF`), as `Term.denoteTyped` reads a constructor application. -/
noncomputable def ctorVal (ufInterp : UFInterp σ 𝒜) (d : String) (θ : List TermType) (c : String)
    (fts : List TermType) :
    HList (TermType.denoteTyped σ 𝒜) fts → TermType.denoteTyped σ 𝒜 (.constr d θ) :=
  UF.applyDenoteTyped' σ 𝒜 fts (.constr d θ)
    (ufInterp (datatypeOpUF .constructor c fts (.constr d θ)))

/-- The value of the tester of the constructor `c` of the datatype `d` at the instance `θ` on `v`,
    as `Term.denoteTyped` reads a tester application. -/
noncomputable def testerVal (ufInterp : UFInterp σ 𝒜) (d : String) (θ : List TermType) (c : String)
    (v : TermType.denoteTyped σ 𝒜 (.constr d θ)) : Bool :=
  UF.applyDenoteTyped' σ 𝒜 [.constr d θ] .bool
    (ufInterp (datatypeOpUF .tester c [.constr d θ] .bool)) (.cons v .nil)

/-- The value of the selector `s` of the datatype `d` at the instance `θ`, of sort `ft`, on `v`, as
    `Term.denoteTyped` reads a selector application. -/
noncomputable def selectorVal (ufInterp : UFInterp σ 𝒜) (d : String) (θ : List TermType)
    (s : String) (ft : TermType) (v : TermType.denoteTyped σ 𝒜 (.constr d θ)) :
    TermType.denoteTyped σ 𝒜 ft :=
  UF.applyDenoteTyped' σ 𝒜 [.constr d θ] ft
    (ufInterp (datatypeOpUF .selector s [.constr d θ] ft)) (.cons v .nil)

/-- The laws of the datatype `d` with type parameters `ps` and constructors `cs` at the instance
    `θ`, for the interpretation of functions `ufInterp`:
    - disjointness: constructors at two different positions of `cs` never give the same value;
    - injectivity: a constructor gives the same value only for the same field values;
    - testers: the tester of a constructor holds exactly of the values that constructor gives;
    - selectors: the selector of the `i`-th field of a constructor, applied to a value that
      constructor gives, is the `i`-th field value.
    Nothing is said of a selector applied to a value of another constructor: SMT-LIB leaves that
    value unspecified. -/
structure DeclLaws (ufInterp : UFInterp σ 𝒜) (d : String) (ps : List String)
    (cs : List RConstructor) (θ : List TermType) : Prop where
  disjoint : ∀ (i j : Nat) (ci cj : RConstructor), cs[i]? = some ci → cs[j]? = some cj → i ≠ j →
    ∀ xs ys, ctorVal ufInterp d θ ci.name (fieldSorts ps θ ci) xs ≠
      ctorVal ufInterp d θ cj.name (fieldSorts ps θ cj) ys
  injective : ∀ c ∈ cs, ∀ xs ys,
    ctorVal ufInterp d θ c.name (fieldSorts ps θ c) xs =
      ctorVal ufInterp d θ c.name (fieldSorts ps θ c) ys → xs = ys
  tester : ∀ c ∈ cs, ∀ v, testerVal ufInterp d θ c.name v = true ↔
    ∃ xs, v = ctorVal ufInterp d θ c.name (fieldSorts ps θ c) xs
  selector : ∀ c ∈ cs, ∀ (i : Nat) (s : String) (ft : TermType), c.args[i]? = some (s, ft) →
    ∀ (h : (fieldSorts ps θ c)[i]? = some (TermType.substParams ps θ ft)) xs,
      selectorVal ufInterp d θ s (TermType.substParams ps θ ft)
        (ctorVal ufInterp d θ c.name (fieldSorts ps θ c) xs) = xs.get i h

/-- The induction hypothesis on the field values `xs` of sorts `fts`: `P D θ' x` holds of every
    field value `x` whose sort is `.constr D θ'` with `D` one of `names` and `θ'` the instance
    `θ`. -/
def FieldsIH (names : List String) (θ : List TermType)
    (P : (D : String) → (θ' : List TermType) → TermType.denoteTyped σ 𝒜 (.constr D θ') → Prop) :
    (fts : List TermType) → HList (TermType.denoteTyped σ 𝒜) fts → Prop
  | [], .nil => True
  | .constr D θ' :: rest, .cons x xs =>
    (D ∈ names → θ' = θ → P D θ' x) ∧ FieldsIH names θ P rest xs
  | .prim _ :: rest, .cons _ xs => FieldsIH names θ P rest xs
  | .option _ :: rest, .cons _ xs => FieldsIH names θ P rest xs

/-- Induction over the mutual block `block` at the instance `θ`: a property `P` of the values of the
    block's datatypes at `θ` holds of all of them when every constructor of every datatype of the
    block gives a value of which `P` holds from field values of which the induction hypothesis
    (`FieldsIH`) holds. So the block's datatypes have no values but those their constructors build,
    finitely. Core's semantics has one induction principle over all its datatypes at once
    (`Lambda.ConstrInterpConsistent.constr_induction`), with a hypothesis for every field whose
    sort is a datatype; this law is one for each mutual block and each instance, with hypotheses
    for the fields of the block's own datatypes at the same instance. Each such law is weaker than
    Core's principle; for blocks in the order a type factory adds them (a block refers only to
    blocks before it), the laws of all blocks together say what Core's principle says of the
    datatypes they cover (reviewed, not proved). Here, as in Core, each instance of a parametric
    datatype has a carrier of its own, by its sort; an exported file binds one type constructor
    over every Lean type, and the two readings are related by an isomorphic copy of a declared
    sort's interpretation, which keeps distinct instances distinct (reviewed, not proved either;
    docs/LeanExport.md, "Datatypes"). -/
def BlockInduction (ufInterp : UFInterp σ 𝒜) (block : List DatatypeDecl) (θ : List TermType) :
    Prop :=
  ∀ P : (D : String) → (θ' : List TermType) → TermType.denoteTyped σ 𝒜 (.constr D θ') → Prop,
    (∀ decl ∈ block, ∀ c ∈ decl.2.2,
      ∀ xs : HList (TermType.denoteTyped σ 𝒜) (fieldSorts decl.2.1 θ c),
      FieldsIH (block.map (·.1)) θ P (fieldSorts decl.2.1 θ c) xs →
      P decl.1 θ (ctorVal ufInterp decl.1 θ c.name (fieldSorts decl.2.1 θ c) xs)) →
    ∀ decl ∈ block, ∀ x, P decl.1 θ x

/-- **The datatype laws.** For every mutual block of `dts` and every instance `θ` of the type
    parameters: the laws of each datatype of the block whose parameters `θ` instantiates
    (`DeclLaws`), and, when `θ` instantiates the parameters of every datatype of the block,
    induction over the block (`BlockInduction`). The interpretation of functions `ufInterp` gives
    the datatype operators their meaning (`datatypeOpUF`); with these laws they are the
    constructors, testers and selectors of term algebras, up to the value of a selector on another
    constructor. -/
def DatatypeLaws (dts : DatatypeCtx) (ufInterp : UFInterp σ 𝒜) : Prop :=
  ∀ block ∈ dts, ∀ θ : List TermType,
    (∀ decl ∈ block, θ.length = decl.2.1.length → DeclLaws ufInterp decl.1 decl.2.1 decl.2.2 θ) ∧
    ((∀ decl ∈ block, θ.length = decl.2.1.length) → BlockInduction ufInterp block θ)

end DatatypeLaws

/-! ## Model-side satisfaction (denotation) -/

/-- The trivial sort interpretation, mapping every sort to `Unit`. -/
def defaultσ : SortInterp := fun _ _ => Unit

instance : SortInterp.AllInhabited defaultσ := ⟨fun _ _ => ⟨()⟩⟩

variable {σ : SortInterp} {𝒜 : ArrayTheory} [SortInterp.AllInhabited σ]

/-- Build a `VarEnv` binding the variables `bvs` to an HList of values, with `default` elsewhere. -/
def hlToEnv : (bvs : TermVarCtx) → HList (TermType.denoteTyped σ 𝒜) (bvs.map (·.ty)) → VarEnv σ 𝒜
  | [], _ => fun _ => default
  | v :: rest, hl =>
    match hl with
    | .cons x xs => fun w => if h : w = v then cast (by rw [h]) x else hlToEnv rest xs w

/-- `ufInterp` is consistent with the interpreted function `f`: for every argument valuation, `ufInterp`
    applied to `f`'s UF signature equals the denotation of `f.body` under the environment binding `f`'s
    parameters to those arguments. -/
def IF.UFConsistent {uss : USCtx} {dts : DatatypeCtx} {ufs : UFCtx} (f : IF)
    (htc : IF.WF uss dts ufs f)
    (ufInterp : UFInterp σ 𝒜) (divByZero modByZero : Int → Int) : Prop :=
  ∀ hl : HList (TermType.denoteTyped σ 𝒜) f.toUF.args,
    UF.applyDenoteTyped σ 𝒜 f.toUF (ufInterp f.toUF) hl
    = Term.denoteTyped ufInterp (hlToEnv f.args hl) divByZero modByZero f.body f.out htc

/-- **`ufInterp` respects the whole `define-fun` preamble `fs`.** -/
def IFs.UFConsistent {uss : USCtx} {dts : DatatypeCtx} {ufs : UFCtx} (fs : List IF)
    (htc : ∀ f ∈ fs, IF.WF uss dts ufs f)
    (ufInterp : UFInterp σ 𝒜) (divByZero modByZero : Int → Int) : Prop :=
  ∀ (f : IF) (hmem : f ∈ fs),
    IF.UFConsistent f (htc f hmem) ufInterp divByZero modByZero

/-- The SMT variable environment. -/
noncomputable def mkVarEnv : VarEnv defaultσ SmtArrayTheory :=
  fun v => (default : TermType.denoteTyped defaultσ SmtArrayTheory v.ty)

/-- The query is satisfiable together with `lits`: there is a model — a sort interpretation, array
    theory, UF interpretation, and variable environment — that respects the `define-fun` preamble
    (`IFs.UFConsistent`), satisfies the laws of the query's datatypes (`DatatypeLaws`), and makes
    every persistent assertion and every literal in `lits` denote `true`, all typed against the
    query's sort context `q.uss`, its datatypes and the full context `q.ufs`. -/
def SMTQuery.checkSat (q : SMTQuery) (hwf : SMTQuery.WF q) (lits : List Term)
    (hlits : ∀ t ∈ lits, Term.typeCheck ⟨q.uss, q.ufs, [], q.datatypes⟩ t = .ok .bool) : Prop :=
  ∃ (σ : SortInterp) (hσ : SortInterp.AllInhabited σ) (𝒜 : ArrayTheory)
    (ufInterp : UFInterp σ 𝒜) (smtEnv : VarEnv σ 𝒜) (divByZero modByZero : Int → Int),
    haveI := hσ
    IFs.UFConsistent q.fs hwf.fsTypeCheck ufInterp divByZero modByZero ∧
    DatatypeLaws q.datatypes ufInterp ∧
    (∀ t (ht : t ∈ q.asserts ++ lits),
      Term.denoteTyped ufInterp smtEnv divByZero modByZero t .bool
        (hwf.assertOrLitTypeCheck hlits ht) = true)

/-- The assertions together with `¬obl` are unsatisfiable (equivalently, the assertions entail `obl` —
    see `EntailsObl`). -/
def SMTQuery.UnsatWithNegObl (q : SMTQuery) (hwf : SMTQuery.WF q) : Prop :=
  ¬ q.checkSat hwf [Term.app (.core .not) [q.obl] .bool]
      (fun t ht => by rw [List.mem_singleton] at ht; subst ht; exact hwf.notOblTypeCheck)

/-- The assertions together with `obl` are unsatisfiable (equivalently, the assertions entail `¬obl` —
    see `EntailsNegObl`). -/
def SMTQuery.UnsatWithObl (q : SMTQuery) (hwf : SMTQuery.WF q) : Prop :=
  ¬ q.checkSat hwf [q.obl]
      (fun t ht => by rw [List.mem_singleton] at ht; subst ht; exact hwf.oblWF)

/-- The assertions entail `obl`: in every model respecting the `define-fun` preamble and the laws
    of the query's datatypes (`DatatypeLaws`) in which all persistent assertions denote `true`,
    `obl` denotes `true`. -/
def SMTQuery.EntailsObl (q : SMTQuery) (hwf : SMTQuery.WF q) : Prop :=
  ∀ (σ : SortInterp) (hσ : SortInterp.AllInhabited σ) (𝒜 : ArrayTheory)
    (ufInterp : UFInterp σ 𝒜) (smtEnv : VarEnv σ 𝒜) (divByZero modByZero : Int → Int),
    haveI := hσ
    IFs.UFConsistent q.fs hwf.fsTypeCheck ufInterp divByZero modByZero →
    DatatypeLaws q.datatypes ufInterp →
    (∀ t (ht : t ∈ q.asserts),
      Term.denoteTyped ufInterp smtEnv divByZero modByZero t .bool (hwf.assertsWF t ht) = true) →
    Term.denoteTyped ufInterp smtEnv divByZero modByZero q.obl .bool hwf.oblWF = true

/-- The assertions entail `¬obl`: in every model respecting the `define-fun` preamble and the laws
    of the query's datatypes (`DatatypeLaws`) in which all persistent assertions denote `true`,
    `obl` denotes `false`. -/
def SMTQuery.EntailsNegObl (q : SMTQuery) (hwf : SMTQuery.WF q) : Prop :=
  ∀ (σ : SortInterp) (hσ : SortInterp.AllInhabited σ) (𝒜 : ArrayTheory)
    (ufInterp : UFInterp σ 𝒜) (smtEnv : VarEnv σ 𝒜) (divByZero modByZero : Int → Int),
    haveI := hσ
    IFs.UFConsistent q.fs hwf.fsTypeCheck ufInterp divByZero modByZero →
    DatatypeLaws q.datatypes ufInterp →
    (∀ t (ht : t ∈ q.asserts),
      Term.denoteTyped ufInterp smtEnv divByZero modByZero t .bool (hwf.assertsWF t ht) = true) →
    Term.denoteTyped ufInterp smtEnv divByZero modByZero q.obl .bool hwf.oblWF = false

/-! ## Entailment / unsatisfiability equivalences -/

/-- The assertions entail `obl` iff they are unsatisfiable together with `¬obl`. -/
theorem SMTQuery.entailsObl_iff_unsatWithNegObl (q : SMTQuery) (hwf : SMTQuery.WF q) :
    q.EntailsObl hwf ↔ q.UnsatWithNegObl hwf := by
  constructor
  · -- Entails → Unsat
    intro hE hsat
    obtain ⟨σ, hσ, 𝒜, ufInterp, smtEnv, dz, mz, hUF, hdt, hall⟩ := hsat
    haveI := hσ
    have hasserts : ∀ t (ht : t ∈ q.asserts),
        Term.denoteTyped ufInterp smtEnv dz mz t .bool (hwf.assertsWF t ht) = true := by
      intro t ht
      exact hall t (List.mem_append.mpr (Or.inl ht))
    have hobl := hE σ hσ 𝒜 ufInterp smtEnv dz mz hUF hdt hasserts
    have hlit := hall (Term.app (.core .not) [q.obl] .bool)
      (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
    rw [Term.denoteTyped_not] at hlit
    simp only [cast_eq] at hlit
    -- `hlit : (! denote q.obl) = true`, with a proof-arg defeq to `hwf.oblWF`
    have key : (! Term.denoteTyped ufInterp smtEnv dz mz q.obl .bool hwf.oblWF) = true := hlit
    rw [hobl] at key
    simp at key
  · -- Unsat → Entails
    intro hU σ hσ 𝒜 ufInterp smtEnv dz mz hUF hdt hasserts
    haveI := hσ
    rcases Bool.eq_false_or_eq_true
        (Term.denoteTyped ufInterp smtEnv dz mz q.obl .bool hwf.oblWF) with hb | hb
    · exact hb
    · exfalso
      apply hU
      refine ⟨σ, hσ, 𝒜, ufInterp, smtEnv, dz, mz, hUF, hdt, ?_⟩
      intro t ht
      rcases List.mem_append.mp ht with h | h
      · exact hasserts t h
      · rw [List.mem_singleton] at h
        subst h
        rw [Term.denoteTyped_not]
        simp only [cast_eq]
        show (! Term.denoteTyped ufInterp smtEnv dz mz q.obl .bool hwf.oblWF) = true
        rw [hb]
        rfl

/-- The assertions entail `¬obl` iff they are unsatisfiable together with `obl`. -/
theorem SMTQuery.entailsNegObl_iff_unsatWithObl (q : SMTQuery) (hwf : SMTQuery.WF q) :
    q.EntailsNegObl hwf ↔ q.UnsatWithObl hwf := by
  constructor
  · -- EntailsNeg → Unsat
    intro hE hsat
    obtain ⟨σ, hσ, 𝒜, ufInterp, smtEnv, dz, mz, hUF, hdt, hall⟩ := hsat
    haveI := hσ
    have hasserts : ∀ t (ht : t ∈ q.asserts),
        Term.denoteTyped ufInterp smtEnv dz mz t .bool (hwf.assertsWF t ht) = true := by
      intro t ht
      exact hall t (List.mem_append.mpr (Or.inl ht))
    have hobl := hE σ hσ 𝒜 ufInterp smtEnv dz mz hUF hdt hasserts
    have hlit := hall q.obl (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
    have key : Term.denoteTyped ufInterp smtEnv dz mz q.obl .bool hwf.oblWF = true := hlit
    rw [hobl] at key
    simp at key
  · -- Unsat → EntailsNeg
    intro hU σ hσ 𝒜 ufInterp smtEnv dz mz hUF hdt hasserts
    haveI := hσ
    rcases Bool.eq_false_or_eq_true
        (Term.denoteTyped ufInterp smtEnv dz mz q.obl .bool hwf.oblWF) with hb | hb
    · exfalso
      apply hU
      refine ⟨σ, hσ, 𝒜, ufInterp, smtEnv, dz, mz, hUF, hdt, ?_⟩
      intro t ht
      rcases List.mem_append.mp ht with h | h
      · exact hasserts t h
      · rw [List.mem_singleton] at h
        subst h
        show Term.denoteTyped ufInterp smtEnv dz mz q.obl .bool hwf.oblWF = true
        exact hb
    · exact hb

end Strata.SMT.DenoteTyped
