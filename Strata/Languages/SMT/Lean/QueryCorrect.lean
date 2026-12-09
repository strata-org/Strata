/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init
public import Strata.Languages.SMT.Lean.Query
import all Strata.Languages.SMT.Lean.Query
import all Strata.Languages.SMT.Translate
import all Strata.Languages.SMT.Lean.QueryProps
import all Strata.Languages.SMT.DenoteTyped
import all Strata.Languages.SMT.DenoteTypedProps
import all Strata.Languages.SMT.DenoteTypedSMTQuery
import all Strata.Languages.SMT.Term
import all Strata.Util.OrderedSet
import all Strata.Util.OrderedSetProps

/-!
# Preparation reflects entailment, on well-formed queries

`prepareTerms` turns the assembled query, which is meant to be the query the solver was sent
(that is tested, not proved), into the prepared query. The exported file states a translation
of the prepared query to Lean, which is not proved either (see below).
`prepareTerms_sound` is the direction a proof of that file relies on: when the prepared query
entails its goal, so does the assembled query (`completeContext` of the obligation's context,
definitions and declarations) with the original assumptions and goal. The converse is not
proved. The statement uses Strata's typed SMT semantics (`Strata.SMT.DenoteTyped`) on both
sides: a query is read as an `SMTQuery`, and entailment (`SMTQuery.EntailsObl`) quantifies over
every sort interpretation, array theory, interpretation of the uninterpreted functions that
respects the definitions and gives the query's datatype operators the datatype laws
(`DatatypeLaws`), variable environment, and completion of integer division and modulo by zero.

Its hypothesis `hwf` is that the assembled query is well formed (`SMTQuery.WF`); nothing checks
it at run time, and it covers the whole assembled query, including the definitions and
declarations pruning drops. That the prepared query is then well formed too is proved
(`prepareTerms_WF`), so the theorem has no hypothesis about the prepared query.

**What the theorem covers.** After assembling, `prepareTerms` prunes the query
(`retainFunctions`: it drops the declarations and definitions that the goal, the assumptions and
the context's axioms do not reach), filters it (`admissible`, which only refuses a query and
changes nothing), and normalizes it (`normalizeTerm`, applied to the goal, the assumptions, and
the axioms and definition bodies of the pruned context). It also keeps only the declared sorts
and the sort aliases the pruned query reaches (with the sorts of the fields of the datatypes it
reaches, `withFieldSorts`); `toSMTQuery` ignores the aliases and keeps the declared sorts, which
`SMTQuery.WF` reads (a term may use a declared sort) and `SMTQuery.EntailsObl` does not (it
quantifies over the interpretation of every sort). That the kept declared sorts suffice is part of
`prepareTerms_WF`. Preparation changes no datatype: the prepared query has the datatypes, and so
the datatype laws, of the assembled one. Of the normalization rules the theorem
covers only the one for `distinct` of two or more operands, which becomes the conjunction of the
pairwise disequalities; the other rules have inputs outside `SMTQuery.WF` and are pinned by
`QueryTests`, not proved (below). A binary integer `div` or `mod` is left as it is.

**The fragment.** The theorem's hypothesis is `SMTQuery.WF` (module
`Strata.Languages.SMT.DenoteTypedSMTQuery`) of `toSMTQuery ctx assumptions goal`. `toSMTQuery` makes
every declared symbol of the context (the obligation's declarations among them) a declared
function, every definition of the context (the obligation's definitions among them) a function
definition, in the context's order, and the context's axioms function axioms; its datatypes are
those the solver is sent (`Translate.datatypeBlocks`: of the type factory's blocks, the datatypes
the context has seen, with the names, type parameters and fields the encoder gives them); it
ignores sort aliases. On such a query `SMTQuery.WF` requires:

- the declared and defined names are distinct, none is `$__bv<n>` for a natural number `<n>`
  written in decimal without leading zeros (`$__bv03` is allowed), and none is a name reserved for
  a datatype operator (`$__dt.c.<n>`, `$__dt.t.<n>`, `$__dt.s.<n>`, `datatypeOpId`);
- the datatypes have distinct names, none of them a declared sort's or `Array`, each datatype
  has distinct constructor names and distinct selector names, and each has a value its
  constructors build, found in rounds as Core's type factory finds it (`DatatypesWF`,
  `inhabitedDatatypes`);
- each definition body type-checks to the definition's declared sort, against the declared
  symbols, the definitions before it in the context's order, and its own parameters;
- every axiom, every assumption and the goal type-check to `Bool` (not merely type-check).

All three use `Term.typeCheck` (module `Strata.Languages.SMT.DenoteTyped`) with the declared sorts
of the context (`sorts`) and the sorts of its datatypes (`SMTQuery.uss`), and with its datatypes.
That judgment admits exactly:

- sorts, of every term, quantified variable and applied function's signature: `Bool`, `Int`,
  `String`, `BitVec n`; `Option τ` and `Array κ ν` (the built-in name, two arguments) of admitted
  sorts; a declared sort, with the number of arguments of its declaration, applied to admitted
  sorts; a datatype, with the number of its type parameters, applied to admitted sorts. Not
  `Real`, `RegLan` or sort aliases. A function that is declared and never applied, and a
  definition parameter that is never used, are not checked.
- terms:
  - literals of `Bool`, `Int`, `String` and `BitVec n`;
  - a variable whose innermost binder of that name, an enclosing quantifier or a parameter of the
    definition, has the variable's sort. An outer binder of the right sort does not count when an
    inner one of that name has another, and within one binder list the last binder of a name is
    the innermost;
  - an application of a declared or defined function, with the declared argument and result
    sorts, whose name no enclosing quantified variable or definition parameter has;
  - `not` of one `Bool`; `and`, `or`, `=>` of exactly two `Bool`s; `=` of exactly two terms of
    one sort; `ite` of a `Bool` and two terms of one sort;
  - integer negation of one `Int`; `+`, `-`, `*`, `div`, `mod` of exactly two `Int`s; `<=`, `<`,
    `>=`, `>` of exactly two `Int`s;
  - `distinct` of two or more terms of one sort;
  - `forall` and `exists` with a `Bool` body, admitted binder sorts and well-typed triggers;
  - `none` and `some`; `select` and `store` on an `Array`;
  - a constructor of a datatype applied to arguments of the sorts of its fields at the instance
    its result sort gives (the datatype's type parameters replaced by that sort's arguments);
    a tester of a constructor of the datatype of its one operand; a selector of a field of the
    datatype of its one operand (`constructorFields`, `selectorSort`);
  - in each of these operator applications, the result sort written on the term must be the sort
    the operator gives: `Bool` for `not`, `and`, `or`, `=>`, `=`, the comparisons, `distinct` and a
    tester; `Int` for negation and the arithmetic; the sort of the branches for `ite`; the value
    sort for `select`; the array's own sort for `store`; the field's sort at the instance for a
    selector; for a constructor, a datatype's sort.

Everything else is outside: `abs`, real arithmetic, every bit-vector, string and regex
operation, `option_get`, and every other number of operands.

A datatype operator denotes the interpretation's function at a name reserved for it, and the
datatype laws (disjointness and injectivity of the constructors, induction over each mutual block,
the testers, and a selector on its own constructor; nothing on another constructor) are a
hypothesis of `EntailsObl`, for every datatype of the query and every instance of its type
parameters (`DatatypeLaws`, module `Strata.Languages.SMT.DenoteTypedSMTQuery`).

On a query outside the fragment the theorem says nothing. So the normalization rules for `and`/`or`
with fewer than two operands, for n-ary chains, for n-ary `div` and for `distinct` of zero or one
operand are not covered: their input is never well formed, so the proof still compiles when the
term any of them returns is changed (a change to which terms a rule applies to can reach the
fragment, and the proof covers that); `QueryTests` pins their output instead. The semantics reads
SMT strings as Lean strings, which the solver's are not; preparation refuses strings, so no
exported query relies on that reading.

**The translation to Lean.** The theorem says nothing about the translation to Lean
(`translateQuery`) or about printing. When the query uses integer `div` or `mod`, the translator
gives a division or modulo by zero the value of one of two functions that the proposition
quantifies over, `divByZero` and `modByZero`: it writes `x div y` as
`if y = 0 then divByZero x else x / y`, and `x mod y` likewise with `modByZero` and `%`. That
matches Strata's semantics, where a division or modulo by zero is left to the interpretation:
`EntailsObl` quantifies over the completions (`divByZero` and `modByZero` there, `dz` and `mz` in
the proofs below), and `x div y` denotes `if y = 0 then dz x else x / y`. That the translation
has this meaning is tested, not proved.

The proof has three parts. The stage lemmas (`retainFunctions_eq`, `prepareTerms_eq`) read off
what `prepareTerms` built: the prepared assumptions and goal are the normalized originals, and
every prepared axiom and definition is the normalization of an axiom or definition of the
assembled query. `denote_normalizeTerm` shows that normalization preserves the denotation of a
well-typed term under the same interpretation. `entails_of_normalize` lifts that to queries: an
interpretation that respects the assembled query's definitions and satisfies its axioms and
assumptions also respects the prepared query's definitions and satisfies its axioms and
assumptions, since each of them is the normalization of one of the assembled query's (the
declarations and definitions pruning drops impose nothing on the prepared query). So it satisfies
the prepared goal, which denotes what the original goal does.

`prepareTerms_WF` shows that the prepared query is well formed when the assembled one is.
Normalization keeps typing (`typeCheck_normalizeTerm`). Pruning keeps a sublist of the declarations
and definitions, and a kept term still type-checks, because the functions it applies and the
declared sorts it uses are kept. That pruning keeps them is in
`Strata.Languages.SMT.Lean.QueryProps`. That a term keeps its typing when they are kept, and the
lemma both proofs use, that an operator application's typing depends on its arguments only through
their sorts (`typeCheck_app_map`), are in `Strata.Languages.SMT.DenoteTypedProps`; that a
`define-fun` preamble keeps its well-formedness when only some of its definitions are kept is in
`Strata.Languages.SMT.DenoteTypedSMTQuery`.
-/

namespace Strata.SMT.LeanExport

open Strata.SMT.DenoteTyped
open Classical

/-- The query `(ctx, assumptions, goal)` as the emitter groups it: the context's declared sorts and
the datatypes the solver is sent (`Translate.datatypeBlocks`), its declarations, definitions and
axioms, then the assumptions and the goal. The obligation's own declarations and definitions have
already been folded into `ctx` by `completeContext`. -/
def toSMTQuery (ctx : Core.SMT.Context) (assumptions : List Term) (goal : Term) : SMTQuery where
  sorts := ctx.sorts.toList
  datatypes := (Translate.datatypeBlocks ctx).map (·.map fun d =>
    (d.name, d.params, d.constructors.map fun (n, fs) => { name := n, args := fs }))
  fnDecls := ctx.ufs.toList
  fnDefs := ctx.ifs.toList
  fnAxioms := ctx.axms.toList
  varDecls := []
  varDefs := []
  assumptions := assumptions
  obl := goal

/-! ## What each stage of `prepareTerms` builds -/

open Strata.Util.OrderedKeyedSet in
/-- The axioms of `mapContextTerms f ctx` are those of `ctx` with `f` applied, in the same order. -/
private theorem mapContextTerms_axms_toList (f : Term → Term) (ctx : Core.SMT.Context) :
    (mapContextTerms f ctx).axms.toList = ctx.axms.toList.map f := by
  simp only [mapContextTerms, Util.OrderedSet.toList, Util.OrderedSet.ofArrayUnchecked,
    toList_ofArrayUnchecked, Array.toList_map]
  rfl

open Strata.Util.OrderedKeyedSet in
/-- The definitions of `mapContextTerms f ctx` are those of `ctx` with `f` applied to the body, in
the same order. -/
private theorem mapContextTerms_ifs_toList (f : Term → Term) (ctx : Core.SMT.Context) :
    (mapContextTerms f ctx).ifs.toList =
      ctx.ifs.toList.map fun d => { d with body := f d.body } := by
  simp only [mapContextTerms, toList_ofArrayUnchecked, Array.toList_map, ← toList_eq_toArray_toList]

open Strata.Util.OrderedKeyedSet in
/-- The declarations `retainedContext ctx needed` keeps are those of `ctx` that `needed` has, in
context order. -/
private theorem retainedContext_ufs_toList (ctx : Core.SMT.Context) (needed : Std.HashSet UF) :
    (retainedContext ctx needed).ufs.toList = ctx.ufs.toList.filter needed.contains := by
  simp only [retainedContext, Util.OrderedSet.toList, Util.OrderedSet.ofArrayUnchecked,
    toList_ofArrayUnchecked, Array.toList_filter]
  rfl

open Strata.Util.OrderedKeyedSet in
/-- The definitions `retainedContext ctx needed` keeps are those of `ctx` whose signature `needed`
has, in context order. -/
private theorem retainedContext_ifs_toList (ctx : Core.SMT.Context) (needed : Std.HashSet UF) :
    (retainedContext ctx needed).ifs.toList =
      ctx.ifs.toList.filter fun f => needed.contains f.toUF := by
  simp only [retainedContext, toList_ofArrayUnchecked, Array.toList_filter,
    ← toList_eq_toArray_toList]

/-- A successful pruning `retainFunctions ctx roots` returns `ctx` restricted to the declarations
and definitions that `roots` and the axioms of `ctx` reach, directly or through definition bodies
(`retainedContext` of `neededFunctions`). Its checks, that every needed function is declared or
defined and that no kept definition is recursive, only refuse a context; they do not change it. -/
private theorem retainFunctions_eq {ctx ctx' : Core.SMT.Context} {roots : List Term}
    (h : retainFunctions ctx roots = .ok ctx') :
    ctx' = retainedContext ctx (neededFunctions ctx roots) := by
  unfold retainFunctions at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · exact (Except.ok.inj h).symm

/-- What `prepareTerms` builds, exactly: with `R` the assembled context pruned to the functions
`neededFunctions` finds and `required` the sorts the pruned query reaches (`requiredSorts`) with
the sorts of the fields of the datatypes they reach (`withFieldSorts`), the prepared context is `R`
with the declared sorts and sort aliases the pruned query reaches, its axioms and definition bodies
normalized; the assumptions and the goal are normalized. -/
private theorem prepareTerms_shape
    {context : Core.SMT.Context} {assumptions : List Term} {goal : Term}
    {definitions : List Core.VarDefinition} {declarations : List Core.VarDeclaration}
    {assembled : Core.SMT.Context} {p : PreparedTerms}
    (hassembled : completeContext context definitions declarations = .ok assembled)
    (hprepared : prepareTerms context assumptions goal definitions declarations = .ok p) :
    ∃ R required, R = retainedContext assembled (neededFunctions assembled (goal :: assumptions)) ∧
      required = withFieldSorts R (requiredSorts R (queryTerms R assumptions goal)) ∧
      p = { context := mapContextTerms normalizeTerm { R with
              sorts := .ofArrayUnchecked (reachedSorts R required (reachedAliases R required))
              tySubst := reachedAliases R required }
            assumptions := assumptions.map normalizeTerm
            goal := normalizeTerm goal } := by
  unfold prepareTerms at hprepared
  simp only [bind, Except.bind, pure, Except.pure, hassembled] at hprepared
  split at hprepared
  · exact absurd hprepared (by simp)
  · rename_i pruned hpruned
    obtain rfl := retainFunctions_eq hpruned
    split at hprepared
    · exact absurd hprepared (by simp)
    · obtain rfl := Except.ok.inj hprepared
      exact ⟨_, _, rfl, rfl, rfl⟩

/-- When `prepareTerms` succeeds with `p`, and assembling the context with the obligation's
definitions and declarations (`completeContext`) gives `assembled`, the assumptions and the goal
of `p` are the original ones normalized (`normalizeTerm`), every axiom of `p`'s context is an
axiom of `assembled` normalized, every definition of `p`'s context is a definition of
`assembled` with its body normalized, and `p`'s context has the datatypes of `assembled`. -/
private theorem prepareTerms_eq
    {context : Core.SMT.Context} {assumptions : List Term} {goal : Term}
    {definitions : List Core.VarDefinition} {declarations : List Core.VarDeclaration}
    {assembled : Core.SMT.Context} {p : PreparedTerms}
    (hassembled : completeContext context definitions declarations = .ok assembled)
    (hprepared : prepareTerms context assumptions goal definitions declarations = .ok p) :
    p.assumptions = assumptions.map normalizeTerm ∧
    p.goal = normalizeTerm goal ∧
    (∀ a ∈ p.context.axms.toList, ∃ a₀ ∈ assembled.axms.toList, a = normalizeTerm a₀) ∧
    (∀ f ∈ p.context.ifs.toList,
      ∃ f₀ ∈ assembled.ifs.toList, f = { f₀ with body := normalizeTerm f₀.body }) ∧
    Translate.datatypeBlocks p.context = Translate.datatypeBlocks assembled := by
  obtain ⟨R, required, rfl, -, rfl⟩ := prepareTerms_shape hassembled hprepared
  refine ⟨rfl, rfl, fun a ha => ?_, fun f hf => ?_, rfl⟩
  · simp only [mapContextTerms_axms_toList, List.mem_map] at ha
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    exact ⟨a₀, ha₀, rfl⟩
  · simp only [mapContextTerms_ifs_toList, List.mem_map] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := hf
    simp only [retainedContext_ifs_toList, List.mem_filter] at hf₀
    exact ⟨f₀, hf₀.1, rfl⟩

/-! ## Normalization preserves denotations -/

/-! ### Shapes of normalized terms -/

section Shapes

/-- Normalization leaves a literal unchanged. -/
private theorem normalizeTerm_prim (p : TermPrim) : normalizeTerm (.prim p) = .prim p := by
  simp [normalizeTerm]
/-- Normalization leaves a variable unchanged. -/
private theorem normalizeTerm_var (v : TermVar) : normalizeTerm (.var v) = .var v := by
  simp [normalizeTerm]
/-- Normalization leaves the `Option` constant `none` unchanged. -/
private theorem normalizeTerm_none (ty : TermType) : normalizeTerm (.none ty) = .none ty := by
  simp [normalizeTerm]
/-- Normalization of `some t` normalizes `t` and keeps the `some`. -/
private theorem normalizeTerm_some (t : Term) :
    normalizeTerm (.some t) = .some (normalizeTerm t) := by
  simp [normalizeTerm]
/-- Normalization keeps a quantifier's kind and bound variables and normalizes its body and
every trigger term. -/
private theorem normalizeTerm_quant (q : QuantifierKind) (vs : List TermVar) (tr : List (List Term))
    (b : Term) :
    normalizeTerm (.quant q vs tr b)
      = .quant q vs (tr.map (List.map normalizeTerm)) (normalizeTerm b) := by
  simp [normalizeTerm]
/-- Normalization keeps an application of a declared or defined function and normalizes
its arguments. -/
private theorem normalizeTerm_uf (uf : UF) (args : List Term) (ty : TermType) :
    normalizeTerm (.app (.core (.uf uf)) args ty)
      = .app (.core (.uf uf)) (args.map normalizeTerm) ty := by
  simp [normalizeTerm]
/-- Normalization keeps an application of a datatype operator (a constructor, a tester or a
selector) and normalizes its arguments. -/
private theorem normalizeTerm_datatype_op (k : Op.DatatypeFuncs) (n : String) (args : List Term)
    (ty : TermType) :
    normalizeTerm (.app (.datatype_op k n) args ty)
      = .app (.datatype_op k n) (args.map normalizeTerm) ty := by
  simp [normalizeTerm]
/-- Normalization keeps `not` of one operand and normalizes the operand: it rewrites no `not`. -/
private theorem normalizeTerm_not (t : Term) (ty : TermType) :
    normalizeTerm (.app (.core .not) [t] ty) = .app (.core .not) [normalizeTerm t] ty := by
  simp [normalizeTerm]
/-- Normalization keeps a binary `and` and normalizes its operands: only `and` of fewer
than two operands is rewritten. -/
private theorem normalizeTerm_and (t1 t2 : Term) (ty : TermType) :
    normalizeTerm (.app (.core .and) [t1, t2] ty)
      = .app (.core .and) [normalizeTerm t1, normalizeTerm t2] ty := by
  simp [normalizeTerm]
/-- Normalization keeps a binary `or` and normalizes its operands: only `or` of fewer than
two operands is rewritten. -/
private theorem normalizeTerm_or (t1 t2 : Term) (ty : TermType) :
    normalizeTerm (.app (.core .or) [t1, t2] ty)
      = .app (.core .or) [normalizeTerm t1, normalizeTerm t2] ty := by
  simp [normalizeTerm]
/-- Normalization keeps a binary `=>` and normalizes its operands: it rewrites no `=>`. -/
private theorem normalizeTerm_implies (t1 t2 : Term) (ty : TermType) :
    normalizeTerm (.app (.core .implies) [t1, t2] ty)
      = .app (.core .implies) [normalizeTerm t1, normalizeTerm t2] ty := by
  simp [normalizeTerm]
/-- Normalization keeps a binary `=` and normalizes its operands: only a chain of three or
more operands is rewritten. -/
private theorem normalizeTerm_eq (t1 t2 : Term) (ty : TermType) :
    normalizeTerm (.app (.core .eq) [t1, t2] ty)
      = .app (.core .eq) [normalizeTerm t1, normalizeTerm t2] ty := by
  simp [normalizeTerm]
/-- Normalization keeps an `ite` of three operands and normalizes them: it rewrites no `ite`. -/
private theorem normalizeTerm_ite (c t e : Term) (ty : TermType) :
    normalizeTerm (.app (.core .ite) [c, t, e] ty)
      = .app (.core .ite) [normalizeTerm c, normalizeTerm t, normalizeTerm e] ty := by
  simp [normalizeTerm]
/-- Normalization keeps a unary minus and normalizes its operand: it rewrites no negation. -/
private theorem normalizeTerm_neg (t : Term) (ty : TermType) :
    normalizeTerm (.app (.num .neg) [t] ty) = .app (.num .neg) [normalizeTerm t] ty := by
  simp [normalizeTerm]
/-- Normalization keeps a binary `+` and normalizes its operands: it rewrites no `+`. -/
private theorem normalizeTerm_add (t1 t2 : Term) (ty : TermType) :
    normalizeTerm (.app (.num .add) [t1, t2] ty)
      = .app (.num .add) [normalizeTerm t1, normalizeTerm t2] ty := by
  simp [normalizeTerm]
/-- Normalization keeps a binary `-` and normalizes its operands: it rewrites no `-`. -/
private theorem normalizeTerm_sub (t1 t2 : Term) (ty : TermType) :
    normalizeTerm (.app (.num .sub) [t1, t2] ty)
      = .app (.num .sub) [normalizeTerm t1, normalizeTerm t2] ty := by
  simp [normalizeTerm]
/-- Normalization keeps a binary `*` and normalizes its operands: it rewrites no `*`. -/
private theorem normalizeTerm_mul (t1 t2 : Term) (ty : TermType) :
    normalizeTerm (.app (.num .mul) [t1, t2] ty)
      = .app (.num .mul) [normalizeTerm t1, normalizeTerm t2] ty := by
  simp [normalizeTerm]
/-- Normalization keeps a binary `<=` and normalizes its operands: only a chain of three or
more operands is rewritten. -/
private theorem normalizeTerm_le (t1 t2 : Term) (ty : TermType) :
    normalizeTerm (.app (.num .le) [t1, t2] ty)
      = .app (.num .le) [normalizeTerm t1, normalizeTerm t2] ty := by
  simp [normalizeTerm]
/-- Normalization keeps a binary `<` and normalizes its operands: only a chain of three or
more operands is rewritten. -/
private theorem normalizeTerm_lt (t1 t2 : Term) (ty : TermType) :
    normalizeTerm (.app (.num .lt) [t1, t2] ty)
      = .app (.num .lt) [normalizeTerm t1, normalizeTerm t2] ty := by
  simp [normalizeTerm]
/-- Normalization keeps a binary `>=` and normalizes its operands: only a chain of three or
more operands is rewritten. -/
private theorem normalizeTerm_ge (t1 t2 : Term) (ty : TermType) :
    normalizeTerm (.app (.num .ge) [t1, t2] ty)
      = .app (.num .ge) [normalizeTerm t1, normalizeTerm t2] ty := by
  simp [normalizeTerm]
/-- Normalization keeps a binary `>` and normalizes its operands: only a chain of three or
more operands is rewritten. -/
private theorem normalizeTerm_gt (t1 t2 : Term) (ty : TermType) :
    normalizeTerm (.app (.num .gt) [t1, t2] ty)
      = .app (.num .gt) [normalizeTerm t1, normalizeTerm t2] ty := by
  simp [normalizeTerm]
/-- Normalization keeps a binary integer `div` and normalizes its operands: only `div` of
three or more operands is rewritten, into nested binary `div`s. -/
private theorem normalizeTerm_div (x y : Term) (ty : TermType) :
    normalizeTerm (.app (.num .div) [x, y] ty)
      = .app (.num .div) [normalizeTerm x, normalizeTerm y] ty := by
  simp [normalizeTerm]
/-- Normalization keeps a binary integer `mod` and normalizes its operands: it rewrites no
`mod`. -/
private theorem normalizeTerm_mod (x y : Term) (ty : TermType) :
    normalizeTerm (.app (.num .mod) [x, y] ty)
      = .app (.num .mod) [normalizeTerm x, normalizeTerm y] ty := by
  simp [normalizeTerm]
/-- Normalization keeps an array `select` of two operands and normalizes them: it rewrites
no `select`. -/
private theorem normalizeTerm_select (a i : Term) (ty : TermType) :
    normalizeTerm (.app .select [a, i] ty) =
      .app .select [normalizeTerm a, normalizeTerm i] ty := by
  simp [normalizeTerm]
/-- Normalization keeps an array `store` of three operands and normalizes them: it rewrites
no `store`. -/
private theorem normalizeTerm_store (a i e : Term) (ty : TermType) :
    normalizeTerm (.app .store [a, i, e] ty)
      = .app .store [normalizeTerm a, normalizeTerm i, normalizeTerm e] ty := by
  simp [normalizeTerm]

/-- `conjunction` of an empty list is the literal `true`. -/
private theorem conjunction_nil : conjunction [] = .prim (.bool true) := by
  simp [conjunction]

/-- `conjunction` of a single term is that term, with no `and` around it. -/
private theorem conjunction_single (t : Term) : conjunction [t] = t := by
  simp [conjunction]

/-- `conjunction` of two or more terms, a balanced tree of binary `and`s, is the `and` (of sort
`Bool`) of the conjunction of the first half of the terms, rounded down, and that of the rest. -/
private theorem conjunction_cons_cons (t u : Term) (rest : List Term) :
    conjunction (t :: u :: rest) =
      .app (.core .and) [conjunction ((t :: u :: rest).take ((rest.length + 2) / 2)),
        conjunction ((t :: u :: rest).drop ((rest.length + 2) / 2))] .bool := by
  rw [conjunction]

/-- Normalization turns `distinct` of two or more terms into `conjunction` (a balanced tree of
binary `and`s) of `not (x = y)` for each pair of operand positions, the operands normalized
first. -/
private theorem normalizeTerm_distinct (t1 t2 : Term) (ts : List Term) (ty : TermType) :
    normalizeTerm (.app (.core .distinct) (t1 :: t2 :: ts) ty)
      = conjunction (distinctPairs ((t1 :: t2 :: ts).map normalizeTerm)) := by
  simp only [normalizeTerm, List.map_cons]

end Shapes

/-! ### Denotations -/

/-- Inversion for a well-typed application of a function symbol: if `uf` applied to `args`
type-checks to `τ`, then `uf` is in the context's function list, the arguments type-check one by
one to `uf`'s argument sorts, and `τ` is `uf`'s result sort. -/
private theorem typeCheck_uf_inv {ctx : TypedContext} {uf : UF} {args : List Term}
    {rty τ : TermType}
    (h : Term.typeCheck ctx (.app (.core (.uf uf)) args rty) = .ok τ) :
    uf ∈ ctx.ufs ∧ Term.typeCheckArgs ctx args uf.args = true ∧ τ = uf.out := by
  simp only [Term.typeCheck] at h
  split at h <;> (try split at h) <;> simp_all

section Denotations
variable {σ : SortInterp} {𝒜 : ArrayTheory}

/-- The value of a well-typed array read `select a i`, for any array theory `𝒜` (entailment
quantifies over all of them): `𝒜.select` applied to the value of `a` at its sort `Array k v` and
the value of `i` at the key sort `k`, cast to the term's type `τ` (which is `v`), where `k` and
`v` are the sorts type checking gives `a`. -/
private theorem denoteTyped_select' {ctx : TypedContext} (I : UFInterp σ 𝒜) (env : VarEnv σ 𝒜)
    (dz mz : Int → Int) (a i : Term) (rty τ : TermType)
    (htc : Term.typeCheck ctx (.app .select [a, i] rty) = .ok τ) :
    Term.denoteTyped I env dz mz (.app .select [a, i] rty) τ htc
      = cast (congrArg (TermType.denoteTyped σ 𝒜) (Term.typeCheck_select_inv htc).2.2.2.2.2.symm)
          (𝒜.select
            (Term.denoteTyped I env dz mz a
              (.constr "Array" [(Term.typeCheck_select_inv htc).1,
                (Term.typeCheck_select_inv htc).2.1])
              (Term.typeCheck_select_inv htc).2.2.1)
            (Term.denoteTyped I env dz mz i (Term.typeCheck_select_inv htc).1
              (Term.typeCheck_select_inv htc).2.2.2.1)) := by
  simp only [Term.denoteTyped]

/-- The value of a well-typed array write `store a i e`, for any array theory `𝒜` (entailment
quantifies over all of them): `𝒜.store` applied to the values of `a` at its sort `Array k v`, of
`i` at the key sort `k` and of `e` at the value sort `v`, cast to the term's type `τ` (which is
`Array k v`), where `k` and `v` are the sorts type checking gives `a`. -/
private theorem denoteTyped_store' {ctx : TypedContext} (I : UFInterp σ 𝒜) (env : VarEnv σ 𝒜)
    (dz mz : Int → Int) (a i e : Term) (rty τ : TermType)
    (htc : Term.typeCheck ctx (.app .store [a, i, e] rty) = .ok τ) :
    Term.denoteTyped I env dz mz (.app .store [a, i, e] rty) τ htc
      = cast (congrArg (TermType.denoteTyped σ 𝒜) (Term.typeCheck_store_inv htc).2.2.2.2.2.2.symm)
          (𝒜.store
            (Term.denoteTyped I env dz mz a
              (.constr "Array" [(Term.typeCheck_store_inv htc).1,
                (Term.typeCheck_store_inv htc).2.1])
              (Term.typeCheck_store_inv htc).2.2.1)
            (Term.denoteTyped I env dz mz i (Term.typeCheck_store_inv htc).1
              (Term.typeCheck_store_inv htc).2.2.2.1)
            (Term.denoteTyped I env dz mz e (Term.typeCheck_store_inv htc).2.1
              (Term.typeCheck_store_inv htc).2.2.2.2.1)) := by
  simp only [Term.denoteTyped]

/-- The value of `t` at sort `ty`, or `default` when `t` is not typed at `ty`. -/
noncomputable def valueAt [SortInterp.AllInhabited σ] (I : UFInterp σ 𝒜) (env : VarEnv σ 𝒜)
    (dz mz : Int → Int) (ctx : TypedContext) (ty : TermType) (t : Term) :
    TermType.denoteTyped σ 𝒜 ty :=
  if h : Term.typeCheck ctx t = .ok ty then Term.denoteTyped I env dz mz t ty h else default

/-- On a term that type-checks to `ty`, `valueAt` (the value of a term at a sort, or `default`
when the term does not have that sort) is the term's typed denotation at `ty`. -/
private theorem valueAt_eq [SortInterp.AllInhabited σ] (I : UFInterp σ 𝒜) (env : VarEnv σ 𝒜)
    (dz mz : Int → Int) {ctx : TypedContext} {ty : TermType} {t : Term}
    (h : Term.typeCheck ctx t = .ok ty) :
    valueAt I env dz mz ctx ty t = Term.denoteTyped I env dz mz t ty h := by
  unfold valueAt; rw [dite_eq_left h]

/-- For a list of `n` terms that type-check as arguments against `n` copies of the sort `ty`,
flattening the heterogeneous list of their typed denotations into a plain list
(`hlistReplicateToList`) gives their values at `ty`, term by term (`valueAt`). -/
private theorem hlistReplicateToList_denoteTypedArgs [SortInterp.AllInhabited σ] (I : UFInterp σ 𝒜)
    (env : VarEnv σ 𝒜) (dz mz : Int → Int) {ctx : TypedContext} (ty : TermType) :
    ∀ (args : List Term) (n : Nat) (h : Term.typeCheckArgs ctx args (List.replicate n ty) = true),
      hlistReplicateToList n (Term.denoteTypedArgs I env dz mz args (List.replicate n ty) h)
        = args.map (valueAt I env dz mz ctx ty)
  | [], 0, _ => rfl
  | [], _ + 1, h => by simp [Term.typeCheckArgs, List.replicate_succ] at h
  | _ :: _, 0, h => by simp [Term.typeCheckArgs] at h
  | t :: ts, n + 1, h => by
    have ht : Term.typeCheck ctx t = .ok ty := by
      simp only [List.replicate_succ, Term.typeCheckArgs] at h
      split at h <;> simp_all
    have hts : Term.typeCheckArgs ctx ts (List.replicate n ty) = true := by
      simp only [List.replicate_succ, Term.typeCheckArgs] at h
      split at h <;> simp_all
    show hlistReplicateToList (n + 1)
        (Term.denoteTypedArgs I env dz mz (t :: ts) (ty :: List.replicate n ty) h) = _
    simp only [Term.denoteTypedArgs, hlistReplicateToList, List.map_cons]
    rw [hlistReplicateToList_denoteTypedArgs I env dz mz ty ts n hts, valueAt_eq I env dz mz ht]

/-- If `conjunction us` (the balanced tree of binary `and`s over `us`) type-checks to `Bool`, so
does every term of `us`. -/
private theorem conjunction_typeCheck {ctx : TypedContext} :
    ∀ (us : List Term), Term.typeCheck ctx (conjunction us) = .ok .bool →
      ∀ u ∈ us, Term.typeCheck ctx u = .ok .bool
  | [], _, _, hu => absurd hu (List.not_mem_nil)
  | [t], h, w, hw => by
    rw [List.mem_singleton.mp hw]
    rwa [conjunction_single] at h
  | t :: u :: rest, h, w, hw => by
    rw [conjunction_cons_cons] at h
    obtain ⟨hl, hr, -⟩ := Term.typeCheck_boolBin_inv (op := .and) h (.inl rfl)
    rw [← List.take_append_drop ((rest.length + 2) / 2) (t :: u :: rest)] at hw
    rcases List.mem_append.mp hw with hw | hw
    · exact conjunction_typeCheck _ hl w hw
    · exact conjunction_typeCheck _ hr w hw
termination_by us => us.length
decreasing_by all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

/-- Equal terms denote the same value. -/
private theorem denoteTyped_of_eq (I : UFInterp σ 𝒜) (env : VarEnv σ 𝒜) (dz mz : Int → Int)
    {ctx : TypedContext} {t t' : Term} {τ : TermType} (e : t = t')
    (h : Term.typeCheck ctx t = .ok τ) :
    Term.denoteTyped I env dz mz t τ h = Term.denoteTyped I env dz mz t' τ (e ▸ h) := by
  subst e; rfl

/-- If `conjunction us` (the balanced tree of binary `and`s over `us`, `true` when `us` is empty)
type-checks to `Bool`, it denotes `true` iff every term of `us` does. -/
private theorem denote_conjunction_iff (I : UFInterp σ 𝒜) (env : VarEnv σ 𝒜) (dz mz : Int → Int)
    {ctx : TypedContext} :
    ∀ (us : List Term) (h : Term.typeCheck ctx (conjunction us) = .ok .bool),
      Term.denoteTyped I env dz mz (conjunction us) .bool h = true ↔
        ∀ u (hu : u ∈ us),
          Term.denoteTyped I env dz mz u .bool (conjunction_typeCheck us h u hu) = true
  | [], h => by
    rw [denoteTyped_of_eq I env dz mz conjunction_nil h]
    constructor
    · intro _ u hu; exact absurd hu List.not_mem_nil
    · intro _
      simp only [Term.denoteTyped]
  | [t], h => by
    rw [denoteTyped_of_eq I env dz mz (conjunction_single t) h]
    constructor
    · intro H u hu
      obtain rfl := List.mem_singleton.mp hu
      exact H
    · intro H
      exact H t List.mem_cons_self
  | t :: u :: rest, h => by
    rw [denoteTyped_of_eq I env dz mz (conjunction_cons_cons t u rest) h]
    have h' := (conjunction_cons_cons t u rest) ▸ h
    rw [Term.denoteTyped_and I env dz mz _ _ .bool .bool h']
    simp only [cast_eq, Bool.and_eq_true]
    rw [denote_conjunction_iff I env dz mz _ (Term.typeCheck_boolBin_inv h' (.inl rfl)).1,
      denote_conjunction_iff I env dz mz _ (Term.typeCheck_boolBin_inv h' (.inl rfl)).2.1]
    constructor
    · rintro ⟨h1, h2⟩ w hw
      have hw' := hw
      rw [← List.take_append_drop ((rest.length + 2) / 2) (t :: u :: rest)] at hw'
      rcases List.mem_append.mp hw' with hw' | hw'
      · exact h1 w hw'
      · exact h2 w hw'
    · intro H
      exact ⟨fun w hw => H w (List.mem_of_mem_take hw), fun w hw => H w (List.mem_of_mem_drop hw)⟩
termination_by us => us.length
decreasing_by all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

/-- Let `v` give each term a value, and let `P` be a property of terms that holds of a disequality
`¬(x = y)` between elements of `xs` exactly when `v x ≠ v y`. Then `P` holds of every
disequality in `distinctPairs xs` (one for each pair of positions in `xs`) iff the values of the
elements of `xs` are pairwise different. -/
private theorem distinctPairs_iff_pairwise {α : Type} (v : Term → α) (P : Term → Prop) :
    ∀ (xs : List Term),
      (∀ x ∈ xs, ∀ y ∈ xs,
        P (.app (.core .not) [.app (.core .eq) [x, y] .bool] .bool) ↔ v x ≠ v y) →
      ((∀ u ∈ distinctPairs xs, P u) ↔ (xs.map v).Pairwise (· ≠ ·))
  | [], _ => by simp [distinctPairs]
  | x :: xs, hP => by
    simp only [distinctPairs, List.mem_append, List.map_cons, List.pairwise_cons, List.mem_map]
    rw [← distinctPairs_iff_pairwise v P xs
      (fun a ha b hb => hP a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))]
    constructor
    · intro H
      refine ⟨?_, fun u hu => H u (Or.inr hu)⟩
      rintro _ ⟨y, hy, rfl⟩
      exact (hP x List.mem_cons_self y (List.mem_cons_of_mem x hy)).mp (H _ (Or.inl ⟨y, hy, rfl⟩))
    · rintro ⟨H1, H2⟩ u hu
      rcases hu with ⟨y, hy, rfl⟩ | hu
      · exact (hP x List.mem_cons_self y (List.mem_cons_of_mem x hy)).mpr (H1 _ ⟨y, hy, rfl⟩)
      · exact H2 u hu

/-- A well-typed `distinct` of two or more terms denotes whether the values of its operands at
their common sort `ty` (the sort type checking gives the first operand), computed with
`valueAt`, are pairwise different. -/
private theorem denoteTyped_distinct' [SortInterp.AllInhabited σ] (I : UFInterp σ 𝒜)
    (env : VarEnv σ 𝒜)
    (dz mz : Int → Int) {ctx : TypedContext} (t1 t2 : Term) (ts : List Term) (rty : TermType)
    (htc : Term.typeCheck ctx (.app (.core .distinct) (t1 :: t2 :: ts) rty) = .ok .bool)
    (ty : TermType) (hty : (Term.typeCheck_distinct_inv htc).1 = ty) :
    Term.denoteTyped I env dz mz (.app (.core .distinct) (t1 :: t2 :: ts) rty) .bool htc
      = decide (((t1 :: t2 :: ts).map (valueAt I env dz mz ctx ty)).Pairwise (· ≠ ·)) := by
  simp only [Term.denoteTyped]
  rcases hd : Term.typeCheck_distinct_inv htc with ⟨ty', ht, hts, heq⟩
  rw [hd] at hty
  simp only at hty
  subst ty'
  simp only [cast_eq]
  have hargs : Term.typeCheckArgs ctx (t1 :: t2 :: ts)
      (List.replicate (t1 :: t2 :: ts).length ty) = true := by
    show Term.typeCheckArgs ctx (t1 :: t2 :: ts) (ty :: List.replicate (t2 :: ts).length ty) = true
    simp only [Term.typeCheckArgs, ht, BEq.beq, decide_eq_true_eq, hts, Bool.and_true]
  rw [hlistReplicateToList_denoteTypedArgs I env dz mz ty (t1 :: t2 :: ts) _ hargs]
  exact decide_eq_decide.mpr Iff.rfl

/-- If a list of terms type-checks as arguments against as many copies of the sort `ty` as it has
terms, every term of the list type-checks to `ty`. -/
private theorem typeCheckArgs_replicate_mem {ctx : TypedContext} {ty : TermType} :
    ∀ {args : List Term}, Term.typeCheckArgs ctx args (List.replicate args.length ty) = true →
      ∀ u ∈ args, Term.typeCheck ctx u = .ok ty
  | [], _, _, hu => absurd hu List.not_mem_nil
  | t :: ts, h, u, hu => by
    simp only [List.length_cons, List.replicate_succ, Term.typeCheckArgs] at h
    rcases List.mem_cons.mp hu with rfl | hu
    · split at h <;> simp_all
    · split at h
      · simp only [Bool.and_eq_true] at h
        exact typeCheckArgs_replicate_mem h.2 u hu
      · simp at h

/-- If every term of a list type-checks to `ty`, the list type-checks as arguments against as many
copies of `ty` as it has terms. -/
private theorem typeCheckArgs_replicate_of_mem {ctx : TypedContext} {ty : TermType} :
    ∀ {args : List Term}, (∀ u ∈ args, Term.typeCheck ctx u = .ok ty) →
      Term.typeCheckArgs ctx args (List.replicate args.length ty) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [List.length_cons, List.replicate_succ, Term.typeCheckArgs, h t List.mem_cons_self,
      BEq.rfl, Bool.true_and]
    exact typeCheckArgs_replicate_of_mem fun u hu => h u (List.mem_cons_of_mem t hu)

/-- In a list of two or more terms, every element `u` occurs in one of the disequalities that
`distinctPairs` builds for the list (one `¬(x = y)` for each pair of positions): for some element
`w` of the list, `¬(u = w)` or `¬(w = u)` is among them. -/
private theorem mem_distinctPairs_of_mem {x y : Term} {rest : List Term} {u : Term}
    (hu : u ∈ x :: y :: rest) :
    ∃ w ∈ x :: y :: rest,
      (.app (.core .not) [.app (.core .eq) [u, w] .bool] .bool) ∈ distinctPairs (x :: y :: rest) ∨
      (.app (.core .not) [.app (.core .eq) [w, u] .bool] .bool) ∈
        distinctPairs (x :: y :: rest) := by
  simp only [distinctPairs, List.mem_append, List.mem_map]
  rcases List.mem_cons.mp hu with rfl | hu
  · exact ⟨y, List.mem_cons_of_mem u List.mem_cons_self,
      Or.inl (Or.inl ⟨y, List.mem_cons_self, rfl⟩)⟩
  · exact ⟨x, List.mem_cons_self, Or.inr (Or.inl ⟨u, hu, rfl⟩)⟩

/-- The disequality `¬(a = b)` of two terms of the same sort type-checks to `Bool`. -/
private theorem pair_typeCheck {ctx : TypedContext} {a b : Term} {ty : TermType}
    (ha : Term.typeCheck ctx a = .ok ty) (hb : Term.typeCheck ctx b = .ok ty) :
    Term.typeCheck ctx (.app (.core .not) [.app (.core .eq) [a, b] .bool] .bool) = .ok .bool := by
  simp [Term.typeCheck, ha, hb, bind, Except.bind]

/-- For two terms `a` and `b` of the same sort `ty`, the disequality `¬(a = b)` denotes `true` iff
the values of `a` and `b` at `ty` (computed with `valueAt`) differ. -/
private theorem denote_pair_iff [SortInterp.AllInhabited σ] (I : UFInterp σ 𝒜) (env : VarEnv σ 𝒜)
    (dz mz : Int → Int) {ctx : TypedContext} {a b : Term} {ty : TermType}
    (ha : Term.typeCheck ctx a = .ok ty) (hb : Term.typeCheck ctx b = .ok ty)
    (h : Term.typeCheck ctx (.app (.core .not) [.app (.core .eq) [a, b] .bool] .bool) = .ok .bool) :
    Term.denoteTyped I env dz mz (.app (.core .not) [.app (.core .eq) [a, b] .bool] .bool) .bool h
        = true ↔
      valueAt I env dz mz ctx ty a ≠ valueAt I env dz mz ctx ty b := by
  rw [Term.denoteTyped_not I env dz mz _ .bool .bool h]
  simp only [cast_eq]
  rw [Term.denoteTyped_eq I env dz mz a b .bool .bool (Term.typeCheck_not_inv h).1]
  rcases hs : Term.typeCheck_eq_inv (Term.typeCheck_not_inv h).1 with ⟨τ', q1, q2, -⟩
  have hτ : τ' = ty := (Term.typeOf_of_typeCheck q1).symm.trans (Term.typeOf_of_typeCheck ha)
  subst hτ
  simp only [cast_eq]
  rw [valueAt_eq I env dz mz ha, valueAt_eq I env dz mz hb]
  simp

end Denotations

/-! ### Normalization keeps typing -/

/-- `conjunction` (a balanced tree of binary `and`s, `true` when empty) of terms that type-check
to `Bool` type-checks to `Bool`. -/
private theorem conjunction_typeCheck_of {ctx : TypedContext} :
    ∀ (us : List Term), (∀ u ∈ us, Term.typeCheck ctx u = .ok .bool) →
      Term.typeCheck ctx (conjunction us) = .ok .bool
  | [], _ => by
    rw [conjunction_nil]; simp [Term.typeCheck, TermType.isBase, TermPrim.typeOf]
  | [t], h => by rw [conjunction_single]; exact h t List.mem_cons_self
  | t :: u :: rest, h => by
    rw [conjunction_cons_cons]
    have h1 := conjunction_typeCheck_of ((t :: u :: rest).take ((rest.length + 2) / 2))
      (fun w hw => h w (List.mem_of_mem_take hw))
    have h2 := conjunction_typeCheck_of ((t :: u :: rest).drop ((rest.length + 2) / 2))
      (fun w hw => h w (List.mem_of_mem_drop hw))
    simp only [Term.typeCheck, bind, Except.bind, h1, h2]
    rfl
termination_by us => us.length
decreasing_by all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

/-- Every disequality `¬(x = y)` that `distinctPairs` builds from terms of one sort `ty`
type-checks to `Bool`. -/
private theorem distinctPairs_typeCheck {ctx : TypedContext} {ty : TermType} :
    ∀ (xs : List Term), (∀ x ∈ xs, Term.typeCheck ctx x = .ok ty) →
      ∀ u ∈ distinctPairs xs, Term.typeCheck ctx u = .ok .bool
  | [], _, u, hu => by simp [distinctPairs] at hu
  | x :: rest, h, u, hu => by
    simp only [distinctPairs, List.mem_append, List.mem_map] at hu
    rcases hu with ⟨y, hy, rfl⟩ | hu
    · exact pair_typeCheck (h x List.mem_cons_self) (h y (List.mem_cons_of_mem x hy))
    · exact distinctPairs_typeCheck rest (fun w hw => h w (List.mem_cons_of_mem x hw)) u hu

/-- On a well-typed application other than `distinct`, normalization only normalizes the
arguments: its other rewrites apply to operators with a number of operands at which they do not
type-check. -/
private theorem normalizeTerm_app {ctx : TypedContext} {op : Op} {args : List Term}
    {rty τ : TermType} (hop : op ≠ .core .distinct)
    (h : Term.typeCheck ctx (.app op args rty) = .ok τ) :
    normalizeTerm (.app op args rty) = .app op (args.map normalizeTerm) rty := by
  rw [normalizeTerm.eq_def]
  dsimp only
  split
  all_goals first
    -- the catch-all rule, which only normalizes the arguments
    | rfl
    -- `distinct`, excluded by `hop`
    | exact absurd rfl hop
    -- `and`/`or` with fewer than two operands, n-ary chains and n-ary `div`: at those numbers
    -- of operands the application does not type-check, which contradicts `h`
    | (rename_i heq
       rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
         simp only [List.map_nil, List.map_cons, reduceCtorEq, List.cons.injEq, and_false]
           at heq <;>
         simp [Term.typeCheck] at h)

/-- **Normalization keeps typing.** When `t` type-checks to `τ` in a typing context, so does
`normalizeTerm t`, in the same context. -/
private theorem typeCheck_normalizeTerm {ctx : TypedContext} (t : Term) (τ : TermType)
    (h : Term.typeCheck ctx t = .ok τ) : Term.typeCheck ctx (normalizeTerm t) = .ok τ := by
  match t with
  | .prim p => rw [normalizeTerm_prim]; exact h
  | .var v => rw [normalizeTerm_var]; exact h
  | .none ty => rw [normalizeTerm_none]; exact h
  | .some t1 =>
    rw [normalizeTerm_some]
    simp only [Term.typeCheck] at h ⊢
    obtain ⟨ty1, h1, h⟩ := Except.bind_eq_ok'.mp h
    simp only [typeCheck_normalizeTerm t1 ty1 h1, bind, Except.bind]
    exact h
  | .quant k vs tr body =>
    rw [normalizeTerm_quant]
    exact typeCheck_quant_map (uss := ctx.uss) (ufs := ctx.ufs) (dts := ctx.dts) (Γ := ctx.Γ)
      normalizeTerm (fun a _ τa ha => typeCheck_normalizeTerm a τa ha) (fun _ _ hv => hv) h
  | .app op args rty =>
    have ih : ∀ a ∈ args, ∀ τa, Term.typeCheck ctx a = .ok τa →
        Term.typeCheck ctx (normalizeTerm a) = .ok τa :=
      fun a _ τa ha => typeCheck_normalizeTerm a τa ha
    by_cases hop : op = .core .distinct
    · subst hop
      rcases args with _ | ⟨t1, _ | ⟨t2, ts⟩⟩
      · simp [Term.typeCheck] at h
      · simp [Term.typeCheck] at h
      · rw [normalizeTerm_distinct]
        obtain ⟨ty, h1, hrest, hτ⟩ := Term.typeCheck_distinct_inv h
        subst hτ
        have hrest' := typeCheckArgs_map normalizeTerm (t2 :: ts) _
          (fun a ha => ih a (List.mem_cons_of_mem _ ha)) hrest
        have hall : ∀ x ∈ (t1 :: t2 :: ts).map normalizeTerm, Term.typeCheck ctx x = .ok ty := by
          intro x hx
          rw [List.map_cons, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ih t1 List.mem_cons_self ty h1
          · exact typeCheckArgs_replicate_mem (by rwa [List.length_map]) x hx
        exact conjunction_typeCheck_of _ (distinctPairs_typeCheck _ hall)
    · rw [normalizeTerm_app hop h]
      exact typeCheck_app_map (uss := ctx.uss) (ufs := ctx.ufs) (dts := ctx.dts) (Γ := ctx.Γ)
        normalizeTerm ih (fun _ _ hmem => ⟨hmem, fun _ _ hwf => hwf⟩) (fun _ _ _ hwf => hwf) h
termination_by sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals grind [→ List.sizeOf_lt_of_mem]

/-- Normalization keeps the sort of a well-typed term: when `t` type-checks (`Term.typeCheck`)
at sort `τ`, the sort written on `normalizeTerm t` (`Term.typeOf`, read without type checking)
is `τ`. -/
private theorem typeOf_normalizeTerm {ctx : TypedContext} :
    ∀ {t : Term} {τ : TermType}, Term.typeCheck ctx t = .ok τ →
      (normalizeTerm t).typeOf = τ :=
  fun h => Term.typeOf_of_typeCheck (typeCheck_normalizeTerm _ _ h)

/-! ### Normalization preserves values -/

mutual
/-- Normalization preserves values: if a term `t` type-checks to `τ` in a typing context `ctx` and
`normalizeTerm t` type-checks to `τ` in a typing context `ctx'`, the two denote the same value
under the same interpretation of the functions, variable environment and completions of division
and modulo by zero. The typing in `ctx'` is a hypothesis because the two contexts may differ. By
induction on `t`. -/
private theorem denote_normalizeTerm {σ : SortInterp} {𝒜 : ArrayTheory} [SortInterp.AllInhabited σ]
    (I : UFInterp σ 𝒜) (dz mz : Int → Int) {ctx ctx' : TypedContext}
    (env : VarEnv σ 𝒜) (t : Term) (τ : TermType) (h : Term.typeCheck ctx t = .ok τ)
    (t' : Term) (ht' : t' = normalizeTerm t) (h' : Term.typeCheck ctx' t' = .ok τ) :
    Term.denoteTyped I env dz mz t' τ h' = Term.denoteTyped I env dz mz t τ h := by
  match t with
  | .prim p =>
    rw [normalizeTerm_prim] at ht'; subst ht'
    simp only [Term.denoteTyped]
    cases p <;> rfl
  | .var v =>
    rw [normalizeTerm_var] at ht'; subst ht'
    simp only [Term.denoteTyped]
  | .none ty =>
    rw [normalizeTerm_none] at ht'; subst ht'
    simp only [Term.denoteTyped]
  | .some t1 =>
    rw [normalizeTerm_some] at ht'; subst ht'
    rw [Term.denoteTyped_some I env dz mz t1 τ h, Term.denoteTyped_some I env dz mz _ τ h']
    rcases hs : Term.typeCheck_some_inv h with ⟨a, q, e⟩
    rcases hs' : Term.typeCheck_some_inv h' with ⟨a', q', e'⟩
    subst e
    have hea : a' = a := by injection e' with hea; exact hea.symm
    subst hea
    simp only [cast_eq]
    rw [denote_normalizeTerm I dz mz env t1 a' q _ rfl q']
  | .quant k vs tr body =>
    rw [normalizeTerm_quant] at ht'; subst ht'
    obtain ⟨hb, heq⟩ := Term.typeCheck_quant_inv h
    obtain ⟨hb', -⟩ := Term.typeCheck_quant_inv h'
    subst heq
    rw [Term.denoteTyped_quant_eq I env dz mz k vs tr body h hb,
      Term.denoteTyped_quant_eq I env dz mz k vs _ _ h' hb']
    apply decide_eq_decide.mpr
    cases k
    · exact forall_congr' fun ext => by
        rw [denote_normalizeTerm (ctx := { ctx with Γ := vs.reverse ++ ctx.Γ })
          (ctx' := { ctx' with Γ := vs.reverse ++ ctx'.Γ }) I dz mz _ body .bool hb _ rfl hb']
    · exact exists_congr fun ext => by
        rw [denote_normalizeTerm (ctx := { ctx with Γ := vs.reverse ++ ctx.Γ })
          (ctx' := { ctx' with Γ := vs.reverse ++ ctx'.Γ }) I dz mz _ body .bool hb _ rfl hb']
  | .app (.core (.uf uf)) args rty =>
    rw [normalizeTerm_uf] at ht'; subst ht'
    obtain ⟨-, hargs, heq⟩ := typeCheck_uf_inv h
    obtain ⟨-, hargs', -⟩ := typeCheck_uf_inv h'
    subst heq
    rw [Term.denoteTyped_uf I env dz mz uf args rty uf.out h hargs rfl,
      Term.denoteTyped_uf I env dz mz uf _ rty uf.out h' hargs' rfl]
    simp only [cast_eq]
    rw [denoteArgs_normalizeTerm I dz mz env args uf.args hargs _ rfl hargs']
  | .app (.core .not) [t1] rty =>
    rw [normalizeTerm_not] at ht'; subst ht'
    obtain ⟨-, heq⟩ := Term.typeCheck_not_inv h
    subst heq
    rw [Term.denoteTyped_not I env dz mz t1 rty .bool h,
      Term.denoteTyped_not I env dz mz _ rty .bool h']
    simp only [cast_eq]
    rw [denote_normalizeTerm I dz mz env t1 .bool
      (Term.typeCheck_not_inv h).1 _ rfl (Term.typeCheck_not_inv h').1]
  | .app (.core .and) [t1, t2] rty =>
    rw [normalizeTerm_and] at ht'; subst ht'
    obtain ⟨-, -, heq⟩ := Term.typeCheck_boolBin_inv h (.inl rfl)
    subst heq
    rw [Term.denoteTyped_and I env dz mz t1 t2 rty .bool h,
      Term.denoteTyped_and I env dz mz _ _ rty .bool h']
    simp only [cast_eq]
    rw [denote_normalizeTerm I dz mz env t1 .bool
        (Term.typeCheck_boolBin_inv h (.inl rfl)).1 _ rfl
        (Term.typeCheck_boolBin_inv h' (.inl rfl)).1,
      denote_normalizeTerm I dz mz env t2 .bool
        (Term.typeCheck_boolBin_inv h (.inl rfl)).2.1 _ rfl
        (Term.typeCheck_boolBin_inv h' (.inl rfl)).2.1]
  | .app (.core .or) [t1, t2] rty =>
    rw [normalizeTerm_or] at ht'; subst ht'
    obtain ⟨-, -, heq⟩ := Term.typeCheck_boolBin_inv h (.inr (.inl rfl))
    subst heq
    rw [Term.denoteTyped_or I env dz mz t1 t2 rty .bool h,
      Term.denoteTyped_or I env dz mz _ _ rty .bool h']
    simp only [cast_eq]
    rw [denote_normalizeTerm I dz mz env t1 .bool
        (Term.typeCheck_boolBin_inv h (.inr (.inl rfl))).1 _ rfl
        (Term.typeCheck_boolBin_inv h' (.inr (.inl rfl))).1,
      denote_normalizeTerm I dz mz env t2 .bool
        (Term.typeCheck_boolBin_inv h (.inr (.inl rfl))).2.1 _ rfl
        (Term.typeCheck_boolBin_inv h' (.inr (.inl rfl))).2.1]
  | .app (.core .implies) [t1, t2] rty =>
    rw [normalizeTerm_implies] at ht'; subst ht'
    obtain ⟨-, -, heq⟩ := Term.typeCheck_boolBin_inv h (.inr (.inr rfl))
    subst heq
    rw [Term.denoteTyped_implies I env dz mz t1 t2 rty .bool h,
      Term.denoteTyped_implies I env dz mz _ _ rty .bool h']
    simp only [cast_eq]
    rw [denote_normalizeTerm I dz mz env t1 .bool
        (Term.typeCheck_boolBin_inv h (.inr (.inr rfl))).1 _ rfl
        (Term.typeCheck_boolBin_inv h' (.inr (.inr rfl))).1,
      denote_normalizeTerm I dz mz env t2 .bool
        (Term.typeCheck_boolBin_inv h (.inr (.inr rfl))).2.1 _ rfl
        (Term.typeCheck_boolBin_inv h' (.inr (.inr rfl))).2.1]
  | .app (.core .eq) [t1, t2] rty =>
    rw [normalizeTerm_eq] at ht'; subst ht'
    rw [Term.denoteTyped_eq I env dz mz t1 t2 rty τ h,
      Term.denoteTyped_eq I env dz mz _ _ rty τ h']
    rcases hs : Term.typeCheck_eq_inv h with ⟨a, q1, q2, e⟩
    rcases hs' : Term.typeCheck_eq_inv h' with ⟨a', q1', q2', e'⟩
    subst e
    have hea : a' = a :=
      (Term.typeOf_of_typeCheck q1').symm.trans (typeOf_normalizeTerm q1)
    subst hea
    simp only [cast_eq]
    rw [denote_normalizeTerm I dz mz env t1 a' q1 _ rfl q1',
      denote_normalizeTerm I dz mz env t2 a' q2 _ rfl q2']
  | .app (.core .ite) [c, t1, e] rty =>
    rw [normalizeTerm_ite] at ht'; subst ht'
    rw [Term.denoteTyped_ite I env dz mz c t1 e rty τ h,
      Term.denoteTyped_ite I env dz mz _ _ _ rty τ h']
    rw [denote_normalizeTerm I dz mz env c .bool
        (Term.typeCheck_ite_inv h).1 _ rfl (Term.typeCheck_ite_inv h').1,
      denote_normalizeTerm I dz mz env t1 τ
        (Term.typeCheck_ite_inv h).2.1 _ rfl (Term.typeCheck_ite_inv h').2.1,
      denote_normalizeTerm I dz mz env e τ
        (Term.typeCheck_ite_inv h).2.2 _ rfl (Term.typeCheck_ite_inv h').2.2]
  | .app (.num .neg) [t1] rty =>
    rw [normalizeTerm_neg] at ht'; subst ht'
    obtain ⟨-, heq⟩ := Term.typeCheck_intUn_inv h
    subst heq
    rw [Term.denoteTyped_neg I env dz mz t1 rty .int h,
      Term.denoteTyped_neg I env dz mz _ rty .int h']
    simp only [cast_eq]
    rw [denote_normalizeTerm I dz mz env t1 .int
      (Term.typeCheck_intUn_inv h).1 _ rfl (Term.typeCheck_intUn_inv h').1]
  | .app (.num .add) [t1, t2] rty =>
    rw [normalizeTerm_add] at ht'; subst ht'
    obtain ⟨-, -, heq⟩ := Term.typeCheck_intBin_inv h (.inl rfl)
    subst heq
    rw [Term.denoteTyped_add I env dz mz t1 t2 rty .int h,
      Term.denoteTyped_add I env dz mz _ _ rty .int h']
    simp only [cast_eq]
    rw [denote_normalizeTerm I dz mz env t1 .int
        (Term.typeCheck_intBin_inv h (.inl rfl)).1 _ rfl
        (Term.typeCheck_intBin_inv h' (.inl rfl)).1,
      denote_normalizeTerm I dz mz env t2 .int
        (Term.typeCheck_intBin_inv h (.inl rfl)).2.1 _ rfl
        (Term.typeCheck_intBin_inv h' (.inl rfl)).2.1]
  | .app (.num .sub) [t1, t2] rty =>
    rw [normalizeTerm_sub] at ht'; subst ht'
    obtain ⟨-, -, heq⟩ := Term.typeCheck_intBin_inv h (.inr (.inl rfl))
    subst heq
    rw [Term.denoteTyped_sub I env dz mz t1 t2 rty .int h,
      Term.denoteTyped_sub I env dz mz _ _ rty .int h']
    simp only [cast_eq]
    rw [denote_normalizeTerm I dz mz env t1 .int
        (Term.typeCheck_intBin_inv h (.inr (.inl rfl))).1 _ rfl
        (Term.typeCheck_intBin_inv h' (.inr (.inl rfl))).1,
      denote_normalizeTerm I dz mz env t2 .int
        (Term.typeCheck_intBin_inv h (.inr (.inl rfl))).2.1 _ rfl
        (Term.typeCheck_intBin_inv h' (.inr (.inl rfl))).2.1]
  | .app (.num .mul) [t1, t2] rty =>
    rw [normalizeTerm_mul] at ht'; subst ht'
    obtain ⟨-, -, heq⟩ := Term.typeCheck_intBin_inv h (.inr (.inr (.inl rfl)))
    subst heq
    rw [Term.denoteTyped_mul I env dz mz t1 t2 rty .int h,
      Term.denoteTyped_mul I env dz mz _ _ rty .int h']
    simp only [cast_eq]
    rw [denote_normalizeTerm I dz mz env t1 .int
        (Term.typeCheck_intBin_inv h (.inr (.inr (.inl rfl)))).1 _ rfl
        (Term.typeCheck_intBin_inv h' (.inr (.inr (.inl rfl)))).1,
      denote_normalizeTerm I dz mz env t2 .int
        (Term.typeCheck_intBin_inv h (.inr (.inr (.inl rfl)))).2.1 _ rfl
        (Term.typeCheck_intBin_inv h' (.inr (.inr (.inl rfl)))).2.1]
  | .app (.num .le) [t1, t2] rty =>
    rw [normalizeTerm_le] at ht'; subst ht'
    obtain ⟨-, -, heq⟩ := Term.typeCheck_intCmp_inv h (.inl rfl)
    subst heq
    rw [Term.denoteTyped_le I env dz mz t1 t2 rty .bool h,
      Term.denoteTyped_le I env dz mz _ _ rty .bool h']
    simp only [cast_eq]
    rw [denote_normalizeTerm I dz mz env t1 .int
        (Term.typeCheck_intCmp_inv h (.inl rfl)).1 _ rfl
        (Term.typeCheck_intCmp_inv h' (.inl rfl)).1,
      denote_normalizeTerm I dz mz env t2 .int
        (Term.typeCheck_intCmp_inv h (.inl rfl)).2.1 _ rfl
        (Term.typeCheck_intCmp_inv h' (.inl rfl)).2.1]
  | .app (.num .lt) [t1, t2] rty =>
    rw [normalizeTerm_lt] at ht'; subst ht'
    obtain ⟨-, -, heq⟩ := Term.typeCheck_intCmp_inv h (.inr (.inl rfl))
    subst heq
    rw [Term.denoteTyped_lt I env dz mz t1 t2 rty .bool h,
      Term.denoteTyped_lt I env dz mz _ _ rty .bool h']
    simp only [cast_eq]
    rw [denote_normalizeTerm I dz mz env t1 .int
        (Term.typeCheck_intCmp_inv h (.inr (.inl rfl))).1 _ rfl
        (Term.typeCheck_intCmp_inv h' (.inr (.inl rfl))).1,
      denote_normalizeTerm I dz mz env t2 .int
        (Term.typeCheck_intCmp_inv h (.inr (.inl rfl))).2.1 _ rfl
        (Term.typeCheck_intCmp_inv h' (.inr (.inl rfl))).2.1]
  | .app (.num .ge) [t1, t2] rty =>
    rw [normalizeTerm_ge] at ht'; subst ht'
    obtain ⟨-, -, heq⟩ := Term.typeCheck_intCmp_inv h (.inr (.inr (.inl rfl)))
    subst heq
    rw [Term.denoteTyped_ge I env dz mz t1 t2 rty .bool h,
      Term.denoteTyped_ge I env dz mz _ _ rty .bool h']
    simp only [cast_eq]
    rw [denote_normalizeTerm I dz mz env t1 .int
        (Term.typeCheck_intCmp_inv h (.inr (.inr (.inl rfl)))).1 _ rfl
        (Term.typeCheck_intCmp_inv h' (.inr (.inr (.inl rfl)))).1,
      denote_normalizeTerm I dz mz env t2 .int
        (Term.typeCheck_intCmp_inv h (.inr (.inr (.inl rfl)))).2.1 _ rfl
        (Term.typeCheck_intCmp_inv h' (.inr (.inr (.inl rfl)))).2.1]
  | .app (.num .gt) [t1, t2] rty =>
    rw [normalizeTerm_gt] at ht'; subst ht'
    obtain ⟨-, -, heq⟩ := Term.typeCheck_intCmp_inv h (.inr (.inr (.inr rfl)))
    subst heq
    rw [Term.denoteTyped_gt I env dz mz t1 t2 rty .bool h,
      Term.denoteTyped_gt I env dz mz _ _ rty .bool h']
    simp only [cast_eq]
    rw [denote_normalizeTerm I dz mz env t1 .int
        (Term.typeCheck_intCmp_inv h (.inr (.inr (.inr rfl)))).1 _ rfl
        (Term.typeCheck_intCmp_inv h' (.inr (.inr (.inr rfl)))).1,
      denote_normalizeTerm I dz mz env t2 .int
        (Term.typeCheck_intCmp_inv h (.inr (.inr (.inr rfl)))).2.1 _ rfl
        (Term.typeCheck_intCmp_inv h' (.inr (.inr (.inr rfl)))).2.1]
  | .app (.num .div) [t1, t2] rty =>
    rw [normalizeTerm_div] at ht'; subst ht'
    obtain ⟨-, -, heq⟩ := Term.typeCheck_intBin_inv h (.inr (.inr (.inr (.inl rfl))))
    subst heq
    rw [Term.denoteTyped_div I env dz mz t1 t2 rty .int h,
      Term.denoteTyped_div I env dz mz _ _ rty .int h']
    simp only [cast_eq]
    rw [denote_normalizeTerm I dz mz env t1 .int
        (Term.typeCheck_intBin_inv h (.inr (.inr (.inr (.inl rfl))))).1 _ rfl
        (Term.typeCheck_intBin_inv h' (.inr (.inr (.inr (.inl rfl))))).1,
      denote_normalizeTerm I dz mz env t2 .int
        (Term.typeCheck_intBin_inv h (.inr (.inr (.inr (.inl rfl))))).2.1 _ rfl
        (Term.typeCheck_intBin_inv h' (.inr (.inr (.inr (.inl rfl))))).2.1]
  | .app (.num .mod) [t1, t2] rty =>
    rw [normalizeTerm_mod] at ht'; subst ht'
    obtain ⟨-, -, heq⟩ := Term.typeCheck_intBin_inv h (.inr (.inr (.inr (.inr rfl))))
    subst heq
    rw [Term.denoteTyped_mod I env dz mz t1 t2 rty .int h,
      Term.denoteTyped_mod I env dz mz _ _ rty .int h']
    simp only [cast_eq]
    rw [denote_normalizeTerm I dz mz env t1 .int
        (Term.typeCheck_intBin_inv h (.inr (.inr (.inr (.inr rfl))))).1 _ rfl
        (Term.typeCheck_intBin_inv h' (.inr (.inr (.inr (.inr rfl))))).1,
      denote_normalizeTerm I dz mz env t2 .int
        (Term.typeCheck_intBin_inv h (.inr (.inr (.inr (.inr rfl))))).2.1 _ rfl
        (Term.typeCheck_intBin_inv h' (.inr (.inr (.inr (.inr rfl))))).2.1]
  | .app (.core .distinct) (t1 :: t2 :: ts) rty =>
    rw [normalizeTerm_distinct] at ht'; subst ht'
    have heq : τ = .bool := (Term.typeCheck_distinct_inv h).2.2.2
    subst heq
    rw [denoteTyped_distinct' I env dz mz t1 t2 ts rty h _ rfl]
    generalize hty : (Term.typeCheck_distinct_inv h).1 = ty
    have hargsTy : ∀ u ∈ t1 :: t2 :: ts, Term.typeCheck ctx u = .ok ty := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · rw [← hty]; exact (Term.typeCheck_distinct_inv h).2.1
      · have hts := (Term.typeCheck_distinct_inv h).2.2.1
        rw [hty] at hts
        exact typeCheckArgs_replicate_mem hts u hu
    have hpairTy := conjunction_typeCheck _ h'
    -- every normalized element is typed at `ty`, because it occurs in a pair
    have hTTy : ∀ u ∈ t1 :: t2 :: ts, Term.typeCheck ctx' (normalizeTerm u) = .ok ty := by
      intro u hu
      have hu' : normalizeTerm u ∈
          normalizeTerm t1 :: normalizeTerm t2 :: ts.map normalizeTerm :=
        List.mem_map_of_mem hu
      obtain ⟨w, -, hp | hp⟩ := mem_distinctPairs_of_mem hu'
      · obtain ⟨h1, -⟩ := Term.typeCheck_not_inv (hpairTy _ hp)
        obtain ⟨a, q1, -, -⟩ := Term.typeCheck_eq_inv h1
        have : a = ty :=
          (Term.typeOf_of_typeCheck q1).symm.trans (typeOf_normalizeTerm (hargsTy u hu))
        rw [← this]; exact q1
      · obtain ⟨h1, -⟩ := Term.typeCheck_not_inv (hpairTy _ hp)
        obtain ⟨a, -, q2, -⟩ := Term.typeCheck_eq_inv h1
        have : a = ty :=
          (Term.typeOf_of_typeCheck q2).symm.trans (typeOf_normalizeTerm (hargsTy u hu))
        rw [← this]; exact q2
    apply Bool.eq_iff_iff.mpr
    rw [denote_conjunction_iff I env dz mz _ h', decide_eq_true_iff]
    have key : (∀ u (hu : u ∈ distinctPairs ((t1 :: t2 :: ts).map normalizeTerm)),
        Term.denoteTyped I env dz mz u .bool (conjunction_typeCheck _ h' u hu) = true) ↔
        (∀ u ∈ distinctPairs ((t1 :: t2 :: ts).map normalizeTerm),
          ∀ hu : Term.typeCheck ctx' u = .ok .bool,
            Term.denoteTyped I env dz mz u .bool hu = true) :=
      ⟨fun H u hu _ => H u hu, fun H u hu => H u hu _⟩
    rw [key, distinctPairs_iff_pairwise (valueAt I env dz mz ctx' ty) _ _ (by
      intro a ha b hb
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
      constructor
      · intro H
        exact (denote_pair_iff I env dz mz (hTTy a₀ ha₀) (hTTy b₀ hb₀)
          (pair_typeCheck (hTTy a₀ ha₀) (hTTy b₀ hb₀))).mp (H _)
      · intro H hu
        exact (denote_pair_iff I env dz mz (hTTy a₀ ha₀) (hTTy b₀ hb₀) hu).mpr H)]
    -- the two value lists agree, by the argument lemma
    have hargs : Term.typeCheckArgs ctx (t1 :: t2 :: ts)
        (List.replicate (t1 :: t2 :: ts).length ty) = true :=
      typeCheckArgs_replicate_of_mem hargsTy
    have hargs' : Term.typeCheckArgs ctx' ((t1 :: t2 :: ts).map normalizeTerm)
        (List.replicate (t1 :: t2 :: ts).length ty) = true := by
      have := typeCheckArgs_replicate_of_mem (ctx := ctx') (ty := ty)
        (args := (t1 :: t2 :: ts).map normalizeTerm) (by
          intro u hu
          obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hu
          exact hTTy u₀ hu₀)
      simpa only [List.length_map] using this
    have hvals := denoteArgs_normalizeTerm I dz mz env (t1 :: t2 :: ts)
      (List.replicate (t1 :: t2 :: ts).length ty) hargs _ rfl hargs'
    have hl := congrArg (hlistReplicateToList (t1 :: t2 :: ts).length) hvals
    rw [hlistReplicateToList_denoteTypedArgs I env dz mz ty (t1 :: t2 :: ts) _ hargs,
      hlistReplicateToList_denoteTypedArgs I env dz mz ty _ _ hargs'] at hl
    rw [hl]
  | .app .select [a, i] rty =>
    rw [normalizeTerm_select] at ht'; subst ht'
    rw [denoteTyped_select' I env dz mz a i rty τ h, denoteTyped_select' I env dz mz _ _ rty τ h']
    rcases hs : Term.typeCheck_select_inv h with ⟨k, v, ha, hi, hrty, e⟩
    rcases hs' : Term.typeCheck_select_inv h' with ⟨k', v', ha', hi', hrty', e'⟩
    subst τ
    have hk : k' = k := by
      have hArray := (Term.typeOf_of_typeCheck ha').symm.trans (typeOf_normalizeTerm ha)
      injection hArray with _ hSorts
      injection hSorts with hk
    have hv : v' = v := by
      have hArray := (Term.typeOf_of_typeCheck ha').symm.trans (typeOf_normalizeTerm ha)
      injection hArray with _ hSorts
      injection hSorts with _ hValue
      injection hValue with hv
    subst hk hv
    simp only [cast_eq]
    rw [denote_normalizeTerm I dz mz env a _ ha _ rfl ha',
      denote_normalizeTerm I dz mz env i _ hi _ rfl hi']
  | .app .store [a, i, e] rty =>
    rw [normalizeTerm_store] at ht'; subst ht'
    rw [denoteTyped_store' I env dz mz a i e rty τ h,
      denoteTyped_store' I env dz mz _ _ _ rty τ h']
    rcases hs : Term.typeCheck_store_inv h with ⟨k, v, ha, hi, he, hrty, eq⟩
    rcases hs' : Term.typeCheck_store_inv h' with ⟨k', v', ha', hi', he', hrty', eq'⟩
    subst τ
    have hk : k' = k := by
      have hArray := (Term.typeOf_of_typeCheck ha').symm.trans (typeOf_normalizeTerm ha)
      injection hArray with _ hSorts
      injection hSorts with hk
    have hv : v' = v := by
      have hArray := (Term.typeOf_of_typeCheck ha').symm.trans (typeOf_normalizeTerm ha)
      injection hArray with _ hSorts
      injection hSorts with _ hValue
      injection hValue with hv
    subst hk hv
    simp only [cast_eq]
    rw [denote_normalizeTerm I dz mz env a _ ha _ rfl ha',
      denote_normalizeTerm I dz mz env i _ hi _ rfl hi',
      denote_normalizeTerm I dz mz env e _ he _ rfl he']
  | .app (.datatype_op .constructor c) args rty =>
    rw [normalizeTerm_datatype_op] at ht'; subst ht'
    obtain ⟨fts, hfts, hargs, heq⟩ := Term.typeCheck_ctor_inv h
    obtain ⟨fts', hfts', hargs', -⟩ := Term.typeCheck_ctor_inv h'
    -- The arguments have the same sorts before and after normalization.
    have e : fts' = fts := (typeCheckArgs_typeOf hargs').symm.trans
      (typeCheckArgs_typeOf (typeCheckArgs_map normalizeTerm args fts
        (fun a _ τa ha => typeCheck_normalizeTerm a τa ha) hargs))
    subst e heq
    rw [Term.denoteTyped_ctor I env dz mz c args _ _ h fts' hfts hargs rfl,
      Term.denoteTyped_ctor I env dz mz c _ _ _ h' fts' hfts' hargs' rfl]
    simp only [cast_eq]
    rw [denoteArgs_normalizeTerm I dz mz env args fts' hargs _ rfl hargs']
  | .app (.datatype_op .tester c) [t1] rty =>
    rw [normalizeTerm_datatype_op, List.map_cons, List.map_nil] at ht'; subst ht'
    obtain ⟨ty, ht1, -, heq⟩ := Term.typeCheck_tester_inv h
    obtain ⟨ty', ht1', -, -⟩ := Term.typeCheck_tester_inv h'
    have e : ty' = ty := (Term.typeOf_of_typeCheck ht1').symm.trans (typeOf_normalizeTerm ht1)
    subst e heq
    rw [Term.denoteTyped_tester I env dz mz c t1 rty .bool h ty' ht1 rfl,
      Term.denoteTyped_tester I env dz mz c _ rty .bool h' ty' ht1' rfl]
    simp only [cast_eq]
    rw [denote_normalizeTerm I dz mz env t1 ty' ht1 _ rfl ht1']
  | .app (.datatype_op .selector sel) [t1] rty =>
    rw [normalizeTerm_datatype_op, List.map_cons, List.map_nil] at ht'; subst ht'
    obtain ⟨ty, ht1, -, heq⟩ := Term.typeCheck_selector_inv h
    obtain ⟨ty', ht1', -, -⟩ := Term.typeCheck_selector_inv h'
    have e : ty' = ty := (Term.typeOf_of_typeCheck ht1').symm.trans (typeOf_normalizeTerm ht1)
    subst e heq
    rw [Term.denoteTyped_selector I env dz mz sel t1 _ _ h ty' ht1 rfl,
      Term.denoteTyped_selector I env dz mz sel _ _ _ h' ty' ht1' rfl]
    simp only [cast_eq]
    rw [denote_normalizeTerm I dz mz env t1 ty' ht1 _ rfl ht1']
  | .app (.core .not) [] rty | .app (.core .not) (_ :: _ :: _) rty
  | .app (.core .and) [] rty | .app (.core .and) [_] rty | .app (.core .and) (_ :: _ :: _ :: _) rty
  | .app (.core .or) [] rty | .app (.core .or) [_] rty | .app (.core .or) (_ :: _ :: _ :: _) rty
  | .app (.core .implies) [] rty | .app (.core .implies) [_] rty
  | .app (.core .implies) (_ :: _ :: _ :: _) rty
  | .app (.core .eq) [] rty | .app (.core .eq) [_] rty | .app (.core .eq) (_ :: _ :: _ :: _) rty
  | .app (.core .ite) [] rty | .app (.core .ite) [_] rty | .app (.core .ite) [_, _] rty
  | .app (.core .ite) (_ :: _ :: _ :: _ :: _) rty
  | .app (.core .distinct) [] rty | .app (.core .distinct) [_] rty
  | .app (.num .neg) [] rty | .app (.num .neg) (_ :: _ :: _) rty
  | .app (.num .add) [] rty | .app (.num .add) [_] rty | .app (.num .add) (_ :: _ :: _ :: _) rty
  | .app (.num .sub) [] rty | .app (.num .sub) [_] rty | .app (.num .sub) (_ :: _ :: _ :: _) rty
  | .app (.num .mul) [] rty | .app (.num .mul) [_] rty | .app (.num .mul) (_ :: _ :: _ :: _) rty
  | .app (.num .div) [] rty | .app (.num .div) [_] rty | .app (.num .div) (_ :: _ :: _ :: _) rty
  | .app (.num .mod) [] rty | .app (.num .mod) [_] rty | .app (.num .mod) (_ :: _ :: _ :: _) rty
  | .app (.num .le) [] rty | .app (.num .le) [_] rty | .app (.num .le) (_ :: _ :: _ :: _) rty
  | .app (.num .lt) [] rty | .app (.num .lt) [_] rty | .app (.num .lt) (_ :: _ :: _ :: _) rty
  | .app (.num .ge) [] rty | .app (.num .ge) [_] rty | .app (.num .ge) (_ :: _ :: _ :: _) rty
  | .app (.num .gt) [] rty | .app (.num .gt) [_] rty | .app (.num .gt) (_ :: _ :: _ :: _) rty
  | .app .select [] rty | .app .select [_] rty | .app .select (_ :: _ :: _ :: _) rty
  | .app .store [] rty | .app .store [_] rty | .app .store [_, _] rty
  | .app .store (_ :: _ :: _ :: _ :: _) rty
  | .app (.num .rdiv) _ rty | .app (.num .abs) _ rty
  | .app (.bv _) _ rty | .app (.str _) _ rty
  | .app (.datatype_op .tester _) [] rty | .app (.datatype_op .tester _) (_ :: _ :: _) rty
  | .app (.datatype_op .selector _) [] rty | .app (.datatype_op .selector _) (_ :: _ :: _) rty
  | .app .option_get _ rty =>
    simp [Term.typeCheck] at h

/-- Normalizing every term of an argument list preserves the values: if `args` type-check as
arguments against the sorts `tys` in a typing context `ctx`, and their normalizations against
`tys` in a typing context `ctx'`, the two lists denote the same values under the same
interpretation of the functions, variable environment and completions of division and modulo by
zero. -/
private theorem denoteArgs_normalizeTerm {σ : SortInterp} {𝒜 : ArrayTheory}
    [SortInterp.AllInhabited σ]
    (I : UFInterp σ 𝒜) (dz mz : Int → Int) {ctx ctx' : TypedContext}
    (env : VarEnv σ 𝒜) (args : List Term) (tys : List TermType)
    (h : Term.typeCheckArgs ctx args tys = true)
    (args' : List Term) (hargs' : args' = args.map normalizeTerm)
    (h' : Term.typeCheckArgs ctx' args' tys = true) :
    Term.denoteTypedArgs I env dz mz args' tys h' =
      Term.denoteTypedArgs I env dz mz args tys h := by
  match args, tys with
  | [], [] => subst hargs'; simp only [List.map_nil, Term.denoteTypedArgs]
  | t :: ts, ty :: tys =>
    subst hargs'
    simp only [List.map_cons, Term.denoteTypedArgs]
    congr 1
    · exact denote_normalizeTerm I dz mz env t ty _ _ rfl _
    · exact denoteArgs_normalizeTerm I dz mz env ts tys _ _ rfl _
  | [], _ :: _ => simp [Term.typeCheckArgs] at h
  | _ :: _, [] => simp [Term.typeCheckArgs] at h
end

/-! ## From terms to queries -/

/-- Entailment by a normalized, possibly smaller query implies entailment by the original. The
original query is a context `ctx` with assumptions `A` and goal `G`. The other is a context `ctx'`
whose every definition is a definition of `ctx` with its body normalized and whose every axiom is
the normalization of an axiom of `ctx`, with the normalized assumptions and goal, and with the
datatypes of `ctx`. Both queries are assumed well formed: the declared and defined names are
distinct and none is a reserved binder name, each definition body type-checks to its declared sort
using only its parameters, the declared functions and the definitions before it, and every axiom,
assumption and goal type-checks to `Bool`. Nothing else about `ctx'` matters, since the semantics
quantifies over the interpretation of every function. -/
private theorem entails_of_normalize {ctx ctx' : Core.SMT.Context} {A : List Term} {G : Term}
    (hifs : ∀ f ∈ ctx'.ifs.toList,
      ∃ f₀ ∈ ctx.ifs.toList, f = { f₀ with body := normalizeTerm f₀.body })
    (haxms : ∀ a ∈ ctx'.axms.toList, ∃ a₀ ∈ ctx.axms.toList, a = normalizeTerm a₀)
    (hdts : Translate.datatypeBlocks ctx' = Translate.datatypeBlocks ctx)
    (hwf : (toSMTQuery ctx A G).WF)
    (hwf' : (toSMTQuery ctx' (A.map normalizeTerm) (normalizeTerm G)).WF) :
    (toSMTQuery ctx' (A.map normalizeTerm) (normalizeTerm G)).EntailsObl hwf' →
    (toSMTQuery ctx A G).EntailsObl hwf := by
  intro hE σ hσ 𝒜 I env dz mz hcons hdt hasserts
  -- Every assertion of the prepared query is the normalization of an assertion that holds.
  have hasserts' : ∀ t (ht : t ∈ (toSMTQuery ctx' (A.map normalizeTerm)
      (normalizeTerm G)).asserts),
      Term.denoteTyped I env dz mz t .bool (hwf'.assertsWF t ht) = true := by
    intro t ht
    have ht₀ : ∃ t₀ ∈ (toSMTQuery ctx A G).asserts, t = normalizeTerm t₀ := by
      simp only [toSMTQuery, SMTQuery.asserts, List.mem_append, List.mem_map] at ht ⊢
      rcases ht with ht | ⟨a, ha, rfl⟩
      · obtain ⟨a₀, ha₀, rfl⟩ := haxms t ht
        exact ⟨a₀, Or.inl ha₀, rfl⟩
      · exact ⟨a, Or.inr ha, rfl⟩
    obtain ⟨t₀, ht₀, rfl⟩ := ht₀
    exact (denote_normalizeTerm I dz mz env t₀ .bool (hwf.assertsWF t₀ ht₀)
      _ rfl (hwf'.assertsWF _ ht)).trans (hasserts t₀ ht₀)
  -- Every definition of the prepared query is the normalization of a definition `I` respects.
  have hcons' : IFs.UFConsistent (toSMTQuery ctx' (A.map normalizeTerm)
      (normalizeTerm G)).fs hwf'.fsTypeCheck I dz mz := by
    intro f hmem hl
    have hmem' : f ∈ ctx'.ifs.toList := by simpa [toSMTQuery, SMTQuery.fs] using hmem
    obtain ⟨f₀, hf₀, rfl⟩ := hifs f hmem'
    have hmem₀ : f₀ ∈ (toSMTQuery ctx A G).fs := by simpa [toSMTQuery, SMTQuery.fs] using hf₀
    have h0 := hcons f₀ hmem₀ hl
    show UF.applyDenoteTyped σ 𝒜 f₀.toUF (I f₀.toUF) hl = _
    rw [h0]
    exact (denote_normalizeTerm I dz mz (hlToEnv f₀.args hl) f₀.body f₀.out
      (hwf.fsTypeCheck f₀ hmem₀) _ rfl (hwf'.fsTypeCheck _ hmem)).symm
  -- The two queries have the same datatypes, so the same laws.
  have hdt' :
      DatatypeLaws (toSMTQuery ctx' (A.map normalizeTerm) (normalizeTerm G)).datatypes I := by
    simp only [toSMTQuery, hdts]
    exact hdt
  have hG := hE σ hσ 𝒜 I env dz mz hcons' hdt' hasserts'
  exact (denote_normalizeTerm I dz mz env G .bool hwf.oblWF _ rfl hwf'.oblWF).symm.trans hG

/-- Entailment by a query carries over to an equal query, whatever the proofs that the two are
well formed. -/
private theorem EntailsObl_congr {q q' : SMTQuery} (h : q = q') (hwf : q.WF) (hwf' : q'.WF) :
    q.EntailsObl hwf → q'.EntailsObl hwf' := by
  subst h; exact id

/-! ## Preparation keeps queries well formed -/

/-! ### Normalization keeps a query well formed -/

/-- Replacing every definition body by its normalization keeps a `define-fun` preamble well formed
(`IFsWF`: each body type-checks against the declarations, the definitions before it and its
parameters). -/
private theorem IFsWF_map_normalize {uss : USCtx} {dts : DatatypeCtx} {ufs : UFCtx} {fs : List IF}
    (h : IFsWF uss dts ufs fs) :
    IFsWF uss dts ufs (fs.map fun d => { d with body := normalizeTerm d.body }) := by
  induction h with
  | nil => exact IFsWF.nil
  | @cons ufs f rest hf _ ih =>
    exact IFsWF.cons (typeCheck_normalizeTerm (ctx := ⟨uss, ufs, f.args, dts⟩) f.body f.out hf) ih

/-- **Normalization keeps a query well formed.** Normalizing the goal, the assumptions, and the
axioms and definition bodies of the context (`mapContextTerms normalizeTerm`) keeps
`SMTQuery.WF`. -/
private theorem normalize_WF {ctx : Core.SMT.Context} {A : List Term} {G : Term}
    (h : (toSMTQuery ctx A G).WF) :
    (toSMTQuery (mapContextTerms normalizeTerm ctx) (A.map normalizeTerm)
      (normalizeTerm G)).WF := by
  have hufs : (toSMTQuery (mapContextTerms normalizeTerm ctx) (A.map normalizeTerm)
      (normalizeTerm G)).ufs = (toSMTQuery ctx A G).ufs := by
    simp only [SMTQuery.ufs, toSMTQuery, mapContextTerms_ifs_toList, List.map_map]
    rfl
  have key : ∀ t τ, Term.typeCheck ⟨(toSMTQuery ctx A G).uss, (toSMTQuery ctx A G).ufs, [],
      (toSMTQuery ctx A G).datatypes⟩ t = .ok τ →
      Term.typeCheck ⟨(toSMTQuery (mapContextTerms normalizeTerm ctx) (A.map normalizeTerm)
        (normalizeTerm G)).uss, (toSMTQuery (mapContextTerms normalizeTerm ctx)
        (A.map normalizeTerm) (normalizeTerm G)).ufs, [],
        (toSMTQuery (mapContextTerms normalizeTerm ctx) (A.map normalizeTerm)
        (normalizeTerm G)).datatypes⟩ (normalizeTerm t) = .ok τ := by
    intro t τ ht
    rw [hufs]
    exact typeCheck_normalizeTerm t τ ht
  refine ⟨?_, ?_, IFsWF.nil, ?_, ?_, h.datatypesWF, by rw [hufs]; exact h.no_datatype_op⟩
  · rw [hufs]; exact h.ufsWF
  · show IFsWF (toSMTQuery ctx A G).uss (toSMTQuery ctx A G).datatypes ctx.ufs.toList
      (mapContextTerms normalizeTerm ctx).ifs.toList
    rw [mapContextTerms_ifs_toList]
    exact IFsWF_map_normalize h.fnDefsWF
  · intro t ht
    have ht₀ : ∃ t₀ ∈ (toSMTQuery ctx A G).asserts, t = normalizeTerm t₀ := by
      simp only [toSMTQuery, SMTQuery.asserts, mapContextTerms_axms_toList, List.mem_append,
        List.mem_map] at ht ⊢
      rcases ht with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · exact ⟨a, Or.inl ha, rfl⟩
      · exact ⟨a, Or.inr ha, rfl⟩
    obtain ⟨t₀, ht₀, rfl⟩ := ht₀
    exact key t₀ .bool (h.assertsWF t₀ ht₀)
  · exact key G .bool h.oblWF

/-! ### Pruning keeps a query well formed -/

/-- **Pruning keeps a query well formed.** Keep the declarations and definitions of `ctx` that
`N` has (`retainedContext`) and replace the declared sorts by `sorts` (and the sort aliases, which
`toSMTQuery` ignores). The result is well formed when `ctx` is, provided every term of the pruned
query (`queryTerms`: the goal, the assumptions, the axioms and the kept definition bodies) applies
only functions `N` has (`hfun`), every declared sort of `ctx` that type checking checks in such
a term (by name and number of arguments, in a sort it checks or a sort that one is built from) is in
`sorts` (`hsort`), and every sort of `sorts` is a declared sort of `ctx` (`hsub`). The datatypes
stay those of `ctx`. -/
private theorem prune_WF {ctx : Core.SMT.Context} {A : List Term} {G : Term}
    {N : Std.HashSet UF} {sorts : Util.OrderedSet Strata.SMT.Sort}
    {aliases : Map String TermType}
    (h : (toSMTQuery ctx A G).WF)
    (hfun : ∀ t ∈ queryTerms (retainedContext ctx N) A G, FunsIn N t)
    (hsort : ∀ t ∈ queryTerms (retainedContext ctx N) A G, ∀ s, SubTerm s t →
      ∀ ty, checkedSort s ty → ∀ id args, SortPart (.constr id args) ty →
      ∀ srt ∈ ctx.sorts.toList, srt.name = id → srt.arity = args.length → srt ∈ sorts.toList)
    (hsub : ∀ srt ∈ sorts.toList, srt ∈ ctx.sorts.toList) :
    (toSMTQuery { retainedContext ctx N with sorts := sorts, tySubst := aliases } A G).WF := by
  have hufsR := retainedContext_ufs_toList ctx N
  have hifsR := retainedContext_ifs_toList ctx N
  -- The pruned query's functions, in order.
  have hq'ufs : (toSMTQuery { retainedContext ctx N with sorts := sorts, tySubst := aliases }
      A G).ufs = ctx.ufs.toList.filter N.contains ++
        (ctx.ifs.toList.filter fun f => N.contains f.toUF).map IF.toUF := by
    simp only [SMTQuery.ufs, toSMTQuery, List.map_nil, List.append_nil]
    rw [hufsR, hifsR]
  have hqufs : (toSMTQuery ctx A G).ufs = ctx.ufs.toList ++ ctx.ifs.toList.map IF.toUF := by
    simp only [SMTQuery.ufs, toSMTQuery, List.map_nil, List.append_nil]
  -- A function the assembled query has and `N` holds is one the pruned query has.
  have hbase : ∀ u ∈ (toSMTQuery ctx A G).ufs, N.contains u = true →
      u ∈ (toSMTQuery { retainedContext ctx N with sorts := sorts, tySubst := aliases }
        A G).ufs := by
    intro u hu hN
    rw [hqufs] at hu
    rw [hq'ufs]
    rcases List.mem_append.mp hu with hu | hu
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hu, hN⟩)
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hu
      exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hg, hN⟩))
  have hsorts : ∀ t ∈ queryTerms (retainedContext ctx N) A G, ∀ s, SubTerm s t →
      ∀ ty, checkedSort s ty → TermType.WFSort (toSMTQuery ctx A G).uss ty = true →
        TermType.WFSort
          (toSMTQuery { retainedContext ctx N with sorts := sorts, tySubst := aliases } A G).uss
          ty = true := by
    intro t ht s hs ty hty
    apply WFSort_restrict ty
    intro id args hpart srt hsrt hname harity
    rcases List.mem_append.mp hsrt with hsrt | hsrt
    · exact List.mem_append_left _ (hsort t ht s hs ty hty id args hpart srt hsrt hname harity)
    · exact List.mem_append_right _ hsrt
  have hterm : ∀ t ∈ queryTerms (retainedContext ctx N) A G,
      Term.typeCheck ⟨(toSMTQuery ctx A G).uss, (toSMTQuery ctx A G).ufs, [],
        (toSMTQuery ctx A G).datatypes⟩ t = .ok .bool →
      Term.typeCheck ⟨(toSMTQuery { retainedContext ctx N with sorts := sorts, tySubst := aliases }
        A G).uss, (toSMTQuery { retainedContext ctx N with sorts := sorts, tySubst := aliases }
        A G).ufs, [], (toSMTQuery ctx A G).datatypes⟩ t = .ok .bool := by
    intro t ht htc
    exact typeCheck_restrict [] t .bool
      (fun s hs uf args rty e hmem => hbase uf hmem (hfun t ht s hs uf args rty e))
      (hsorts t ht) htc
  -- The kept names are a sublist of the assembled ones.
  have hkept : (toSMTQuery { retainedContext ctx N with sorts := sorts, tySubst := aliases }
      A G).ufs.Sublist (toSMTQuery ctx A G).ufs := by
    rw [hq'ufs, hqufs]
    exact List.Sublist.append (List.filter_sublist)
      ((List.filter_sublist).map IF.toUF)
  have hsubId := hkept.map (·.id)
  refine ⟨?_, ?_, IFsWF.nil, ?_, ?_, ?_,
    fun hd k n hn => h.no_datatype_op hd k n (hsubId.subset hn)⟩
  · exact ⟨h.ufsWF.uf_nodup.sublist hsubId,
      fun n hn => h.ufsWF.no_reserved n (hsubId.subset hn)⟩
  · show IFsWF (toSMTQuery { retainedContext ctx N with sorts := sorts, tySubst := aliases }
      A G).uss (toSMTQuery ctx A G).datatypes (retainedContext ctx N).ufs.toList
      (retainedContext ctx N).ifs.toList
    rw [hifsR, hufsR]
    refine IFsWF_filter h.fnDefsWF _ ?_ ?_
    · intro u hu hN
      exact List.mem_filter.mpr ⟨hu, hN⟩
    · intro f hf hN
      have hmem : f.body ∈ queryTerms (retainedContext ctx N) A G := by
        simp only [queryTerms, List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inr ⟨f, by rw [hifsR]; exact List.mem_filter.mpr ⟨hf, hN⟩, rfl⟩
      exact ⟨hfun f.body hmem, hsorts f.body hmem⟩
  · intro t ht
    have ht' : t ∈ (toSMTQuery ctx A G).asserts := ht
    apply hterm t _ (h.assertsWF t ht')
    simp only [toSMTQuery, SMTQuery.asserts, List.mem_append] at ht'
    simp only [queryTerms, List.mem_cons, List.mem_append]
    rcases ht' with ht' | ht'
    · exact Or.inl (Or.inr ht')
    · exact Or.inl (Or.inl (Or.inr ht'))
  · exact hterm G (List.mem_cons_self) h.oblWF
  · -- The datatypes are those of `ctx`, and the declared sorts some of its.
    obtain ⟨hn, hd, ha, hc, hs, hi, hf⟩ := h.datatypesWF
    exact ⟨hn, fun d hd' s hs' => hd d hd' s (hsub s hs'), ha, hc, hs, hi, hf⟩

/-! ### The main theorems: `prepareTerms_WF` and `prepareTerms_sound` -/

/-- In a well-formed query the definitions have distinct signatures: their names are distinct. -/
private theorem ifs_toUF_inj {ctx : Core.SMT.Context} {A : List Term} {G : Term}
    (h : (toSMTQuery ctx A G).WF) :
    ∀ f ∈ ctx.ifs.toList, ∀ f' ∈ ctx.ifs.toList, f.toUF = f'.toUF → f = f' := by
  intro f hf f' hf' e
  have hnd := h.ufsWF.uf_nodup
  simp only [SMTQuery.ufs, toSMTQuery, List.map_nil, List.append_nil, List.map_append,
    List.map_map] at hnd
  exact List.nodup_map_injOn (List.nodup_append.mp hnd).2.1 hf hf'
    (by simp only [Function.comp_apply]; rw [e])

/-- **Preparation keeps queries well formed.** If `prepareTerms` accepts a query and the assembled
query (the context that `completeContext` builds from the query's context, definitions and
declarations, with the original assumptions and goal) is well formed (`SMTQuery.WF`), so is the
prepared query. -/
theorem prepareTerms_WF
    {context : Core.SMT.Context} {assumptions : List Term} {goal : Term}
    {definitions : List Core.VarDefinition} {declarations : List Core.VarDeclaration}
    {assembled : Core.SMT.Context} {p : PreparedTerms}
    (hassembled : completeContext context definitions declarations = .ok assembled)
    (hprepared : prepareTerms context assumptions goal definitions declarations = .ok p)
    (hwf : (toSMTQuery assembled assumptions goal).WF) :
    (toSMTQuery p.context p.assumptions p.goal).WF := by
  obtain ⟨R, required, hR, hreq, rfl⟩ := prepareTerms_shape hassembled hprepared
  have hclosed := neededFunctions_closed assembled (goal :: assumptions) (ifs_toUF_inj hwf)
  subst hreq
  subst hR
  apply normalize_WF
  apply prune_WF hwf
  · intro t ht
    simp only [queryTerms, List.mem_append, List.mem_cons, List.mem_map] at ht
    rcases ht with ((rfl | hA) | hax) | ⟨f, hf, rfl⟩
    · exact hclosed.1 _ (List.mem_append_left _ List.mem_cons_self)
    · exact hclosed.1 t (List.mem_append_left _ (List.mem_cons_of_mem _ hA))
    · exact hclosed.1 t (List.mem_append_right _ hax)
    · rw [retainedContext_ifs_toList, List.mem_filter] at hf
      exact hclosed.2 f hf.1 hf.2
  · exact mem_reachedSorts
      (retainedContext assembled (neededFunctions assembled (goal :: assumptions)))
      (queryTerms (retainedContext assembled (neededFunctions assembled (goal :: assumptions)))
        assumptions goal) _ (fun _ hx => Array.mem_append_left _ hx) _
  · exact reachedSorts_sub _ _ _

/-- **Preparation reflects entailment.** If `prepareTerms` accepts a query, the assembled query
(the context that `completeContext` builds from the query's context, definitions and
declarations, with the original assumptions and goal) is well formed (`SMTQuery.WF`), and the
prepared query entails its goal in every model, then the assembled query entails the original goal
in every model. The prepared query is then well formed too (`prepareTerms_WF`); its entailment is
read with that proof. -/
theorem prepareTerms_sound
    {context : Core.SMT.Context} {assumptions : List Term} {goal : Term}
    {definitions : List Core.VarDefinition} {declarations : List Core.VarDeclaration}
    {assembled : Core.SMT.Context} {p : PreparedTerms}
    (hassembled : completeContext context definitions declarations = .ok assembled)
    (hprepared : prepareTerms context assumptions goal definitions declarations = .ok p)
    (hwf : (toSMTQuery assembled assumptions goal).WF) :
    (toSMTQuery p.context p.assumptions p.goal).EntailsObl
        (prepareTerms_WF hassembled hprepared hwf) →
    (toSMTQuery assembled assumptions goal).EntailsObl hwf := by
  obtain ⟨hA, hG, haxms, hifs, hdts⟩ := prepareTerms_eq hassembled hprepared
  have hq : toSMTQuery p.context p.assumptions p.goal
      = toSMTQuery p.context (assumptions.map normalizeTerm) (normalizeTerm goal) := by
    rw [hA, hG]
  intro hE
  have hwf'' := hq ▸ prepareTerms_WF hassembled hprepared hwf
  exact entails_of_normalize hifs haxms hdts hwf hwf'' (EntailsObl_congr hq _ hwf'' hE)

end Strata.SMT.LeanExport
