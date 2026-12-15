/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.NameSets
import Strata.Util.NameProofs
import Strata.Util.StringProps
import Strata.Util.ListUtilsProps
import Strata.Languages.Core.ProgramProps
import all Strata.Languages.Core.NameSets

/-! # Properties of the name sets of a program

Key results:
- `Program.not_startsWith_of_noConflict` — when the known prefixes of a program cover its
  internal names and none is comparable with a prefix, no internal name starts with that prefix,
  so a pass may number names with it without looking at the program's names.
- `Program.freshPrefix_free`, `Program.freshPrefix_prefix`, `Program.startsWith_freshPrefix_false`
  — no internal name of a program starts with the prefix `Program.freshPrefix` chooses, which
  starts with its base.
- `Program.identPrefixesCovered_of_none` — a program that records no prefixes is covered by the
  prefixes collected on demand.
- `Program.prefixesRecorded_of_sub` — a program with another's record of prefixes and only
  internal names of the other starts each internal name with a known prefix that is the name's
  own or has no `@`, when the other does.
- `Program.addIdentPrefixes_decls` — recording prefixes keeps the declarations.
- `Program.mem_varNames_of_find?` — the formals of a procedure are among the program's variable
  names.
- `Program.mem_internalNames_of_formal`, `Program.mem_internalNames_of_body` — the internal
  formals of a procedure, and the internal variables and block labels its structured body
  defines, are internal names of the program.
-/

public section

namespace Core

/-! ## Recorded prefixes of internal names -/

/-- Recording prefixes keeps the declarations. -/
@[simp] theorem Program.addIdentPrefixes_decls (p : Program) (pfxs : List String) :
    (p.addIdentPrefixes pfxs).decls = p.decls := rfl

/-- The prefix (`Strata.Name.internalPrefixOf`) of every internal name of `p` is among the
    prefixes `collectIdentPrefixes` lists. -/
private theorem Program.internalPrefixOf_mem_collect {p : Program} {n : String}
    (hn : n ∈ p.internalNames) :
    Strata.Name.internalPrefixOf n ∈ p.collectIdentPrefixes := by
  unfold Program.collectIdentPrefixes
  rw [Std.HashSet.mem_toList]
  have key : ∀ (l : List String) (s : Std.HashSet String),
      (n ∈ l ∨ Strata.Name.internalPrefixOf n ∈ s) →
      Strata.Name.internalPrefixOf n ∈
        l.foldl (fun s n => s.insert (Strata.Name.internalPrefixOf n)) s := by
    intro l
    induction l with
    | nil => intro s h; simpa using h
    | cons x xs ih =>
      intro s h
      apply ih
      rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (Std.HashSet.mem_insert_self ..)
        · exact Or.inl h
      · exact Or.inr (Std.HashSet.mem_insert.mpr (Or.inr h))
  exact key _ _ (Or.inl hn)

/-- Every name `Program.internalNames` lists is internal. -/
private theorem Program.isInternal_of_mem_internalNames {p : Program} {n : String}
    (hn : n ∈ p.internalNames) : Strata.Name.isInternal n = true :=
  (List.mem_filter.mp hn).2

/-- A program that records no prefixes is covered by the prefixes collected on demand
    (`Program.knownIdentPrefixes`): a pass that receives it never takes the fast path on an
    unchecked claim. -/
theorem Program.identPrefixesCovered_of_none {p : Program} (h : p.usedIdentPrefixes = none) :
    p.identPrefixesCovered = true := by
  unfold Program.identPrefixesCovered Program.knownIdentPrefixes
  rw [h, Option.getD_none, List.all_eq_true]
  intro n hn
  exact List.any_eq_true.mpr ⟨_, Program.internalPrefixOf_mem_collect hn,
    Strata.Name.startsWith_internalPrefixOf (Program.isInternal_of_mem_internalNames hn)⟩

/-- **A program with the record of claimed prefixes of `p` and only internal names of `p` starts
    each internal name with a known prefix that is the name's own prefix
    (`Strata.Name.internalPrefixOf`) or has no `@`, when `p` does**: either both record the same
    prefixes, and the prefix `p` starts the name with serves, or `q` records none and knows the
    prefix of each of its internal names. -/
theorem Program.prefixesRecorded_of_sub {p q : Program}
    (hu : q.usedIdentPrefixes = p.usedIdentPrefixes)
    (hsub : ∀ x, x ∈ q.internalNames → x ∈ p.internalNames)
    (hp : ∀ x ∈ p.internalNames, ∃ l ∈ p.knownIdentPrefixes,
      x.startsWith l = true ∧ (l = Strata.Name.internalPrefixOf x ∨ '@' ∉ l.toList)) :
    ∀ x ∈ q.internalNames, ∃ l ∈ q.knownIdentPrefixes,
      x.startsWith l = true ∧ (l = Strata.Name.internalPrefixOf x ∨ '@' ∉ l.toList) := by
  intro x hx
  unfold Program.knownIdentPrefixes at hp ⊢
  cases hq : q.usedIdentPrefixes with
  | none =>
    rw [Option.getD_none]
    exact ⟨_, Program.internalPrefixOf_mem_collect hx,
      Strata.Name.startsWith_internalPrefixOf (Program.isInternal_of_mem_internalNames hx),
      .inl rfl⟩
  | some l =>
    rw [← hu, hq, Option.getD_some] at hp
    rw [Option.getD_some]
    exact hp x (hsub x hx)

/-- When the used prefixes of `p` cover its internal names and none is comparable with `pfx`, no
    internal name of `p` starts with `pfx`: a pass may number its names with `pfx` without looking
    at the program's names. -/
theorem Program.not_startsWith_of_noConflict {p : Program} {pfx : String}
    (hcov : p.identPrefixesCovered = true) (hfree : p.identPrefixConflicts pfx = [])
    {n : String} (hn : n ∈ p.internalNames) : n.startsWith pfx = false := by
  unfold Program.identPrefixesCovered at hcov
  obtain ⟨q, hq, hnq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hcov n hn)
  have hnc : Strata.Name.prefixesComparable pfx q = false := by
    cases h : Strata.Name.prefixesComparable pfx q
    · rfl
    · have : q ∈ p.identPrefixConflicts pfx := List.mem_filter.mpr ⟨hq, h⟩
      simp [hfree] at this
  cases hp : n.startsWith pfx
  · rfl
  · exfalso
    have h1 := (String.startsWith_string_iff ..).mp hp
    have h2 := (String.startsWith_string_iff ..).mp hnq
    rcases List.prefix_or_prefix_of_prefix h1 h2 with h | h
    · have : Strata.Name.prefixesComparable pfx q = true := by
        simp [Strata.Name.prefixesComparable, (String.startsWith_string_iff ..).mpr h]
      simp [this] at hnc
    · have : Strata.Name.prefixesComparable pfx q = true := by
        simp [Strata.Name.prefixesComparable, (String.startsWith_string_iff ..).mpr h]
      simp [this] at hnc

/-- The formals of a procedure of a program are among the program's variable names. -/
theorem Program.mem_varNames_of_find? {p : Program} {n : Expression.Ident} {proc : Procedure}
    (h : Program.Procedure.find? p n = some proc) {x : Expression.Ident}
    (hx : x ∈ proc.header.inputs.keys ++ proc.header.outputs.keys) : x.name ∈ p.varNames := by
  obtain ⟨md, hmem, -⟩ := Program.Procedure.find?_mem_decls p n proc h
  simp only [Program.varNames, Std.HashSet.mem_ofList, List.contains_iff_mem, List.mem_flatMap]
  refine ⟨.proc proc md, hmem, ?_⟩
  simp only [Procedure.varNames, List.mem_map, List.mem_append]
  exact ⟨x, by simp only [List.mem_append] at hx; grind, rfl⟩


/-! ## Names `Program.internalNames` collects

Every collecting step of `Program.internalNames` only adds names to its accumulator; the internal
formals of a procedure, the internal variables its structured body defines and the internal labels
of the blocks of that body are among the names it collects. -/

namespace Program.InternalNames

open Imperative Lambda

/-- `f` keeps every name of its accumulator. -/
private abbrev Keeps {α : Type} (f : Acc → α → Acc) : Prop := ∀ acc a x, x ∈ acc → x ∈ f acc a

/-- `add` keeps the accumulator. -/
private theorem add_keeps : Keeps add := fun acc n x h => by
  unfold add
  split
  · exact Std.HashSet.mem_insert.2 (.inr h)
  · exact h

/-- `add acc n` holds `n` when `n` is internal. -/
private theorem mem_add {acc : Acc} {n : String} (hn : Strata.Name.isInternal n = true) :
    n ∈ add acc n := by
  simp [add, hn]

/-- A left fold of a step that keeps the accumulator keeps it. -/
private theorem foldl_keeps {α : Type} {f : Acc → α → Acc} (hf : Keeps f) :
    ∀ (l : List α) (acc : Acc) (x : String), x ∈ acc → x ∈ l.foldl f acc :=
  fun l acc x h => List.foldl_inv (x ∈ ·) f l acc h fun b a _ hb => hf b a x hb

/-- A left fold whose step puts `x` in the accumulator at an element of the list holds `x`. -/
private theorem mem_foldl {α : Type} {f : Acc → α → Acc} (hf : Keeps f) {x : String} {a : α}
    (ha : ∀ acc, x ∈ f acc a) : ∀ (l : List α) (acc : Acc), a ∈ l → x ∈ l.foldl f acc
  | b :: l, acc, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact foldl_keeps hf l _ x (ha acc)
    · exact mem_foldl hf ha l _ hm

/-- `addAll` keeps the accumulator. -/
private theorem addAll_keeps : Keeps addAll := fun _ ns _ h => foldl_keeps add_keeps ns _ _ h

mutual
/-- `monoTy` keeps the accumulator. -/
private theorem monoTy_keeps : ∀ (acc : Acc) (t : LMonoTy) (x : String), x ∈ acc → x ∈ monoTy acc t
  | acc, .ftvar n, x, h => add_keeps acc n x h
  | acc, .tcons n args, x, h => monoTys_keeps _ args x (add_keeps acc n x h)
  | _, .bitvec _, _, h => h
/-- `monoTys` keeps the accumulator. -/
private theorem monoTys_keeps :
    ∀ (acc : Acc) (ts : List LMonoTy) (x : String), x ∈ acc → x ∈ monoTys acc ts
  | _, [], _, h => h
  | acc, t :: ts, x, h => monoTys_keeps _ ts x (monoTy_keeps acc t x h)
end

/-- `ty` keeps the accumulator. -/
private theorem ty_keeps : Keeps ty := fun acc t x h => by
  cases t with
  | forAll vs t => exact monoTy_keeps _ t x (addAll_keeps acc vs x h)

/-- `optTy` keeps the accumulator. -/
private theorem optTy_keeps : Keeps optTy := fun acc t x h => by
  cases t with
  | some t => exact monoTy_keeps acc t x h
  | none => exact h

/-- `sort` keeps the accumulator. -/
private theorem sort_keeps : Keeps sort := fun acc _ x h => monoTy_keeps acc _ x h

/-- `sorts` keeps the accumulator. -/
private theorem sorts_keeps : Keeps sorts := fun _ ss _ h => foldl_keeps sort_keeps ss _ _ h

mutual
/-- `const` keeps the accumulator. -/
private theorem const_keeps : ∀ (acc : Acc) (c : LConst) (x : String), x ∈ acc → x ∈ const acc c
  | _, .intConst _, _, h | _, .strConst _ _, _, h | _, .rationalConst _, _, h
  | _, .bitvecConst _ _, _, h | _, .boolConst _, _, h => h
  | acc, .mapConst k v d ⟨es⟩, x, h =>
    constEntries_keeps _ es x (const_keeps _ d x (sort_keeps _ v x (sort_keeps acc k x h)))
  | acc, .sequenceConst s ⟨es⟩, x, h => constElems_keeps _ es x (sort_keeps acc s x h)
  | acc, .dataConst n as s ⟨es⟩, x, h =>
    constElems_keeps _ es x (sorts_keeps _ as x (sort_keeps _ s x (add_keeps acc n x h)))
/-- `constEntries` keeps the accumulator. -/
private theorem constEntries_keeps : ∀ (acc : Acc) (es : List (LConst × LConst)) (x : String),
    x ∈ acc → x ∈ constEntries acc es
  | _, [], _, h => h
  | acc, (a, b) :: rest, x, h =>
    constEntries_keeps _ rest x (const_keeps _ b x (const_keeps acc a x h))
/-- `constElems` keeps the accumulator. -/
private theorem constElems_keeps : ∀ (acc : Acc) (es : List LConst) (x : String),
    x ∈ acc → x ∈ constElems acc es
  | _, [], _, h => h
  | acc, a :: rest, x, h => constElems_keeps _ rest x (const_keeps acc a x h)
end

/-- A successful `exprTree.step` keeps the accumulator. -/
private theorem step_keeps {acc acc' : Acc} {fuel fuel' : Nat} {x : String}
    (h : exprTree.step fuel acc = some (acc', fuel')) (hx : x ∈ acc) : x ∈ acc' := by
  cases fuel <;> simp_all [exprTree.step]

/-- A successful `exprTree` keeps the accumulator. -/
private theorem exprTree_keeps (e : Expression.Expr) :
    ∀ {acc acc' : Acc} {fuel fuel' : Nat} {x : String},
      exprTree acc fuel e = some (acc', fuel') → x ∈ acc → x ∈ acc' := by
  induction e with
  | const _ c => exact fun h hx => step_keeps h (const_keeps _ c _ hx)
  | bvar => exact fun h hx => step_keeps h hx
  | op _ o t => exact fun h hx => step_keeps h (optTy_keeps _ t _ (add_keeps _ _ _ hx))
  | fvar _ v t => exact fun h hx => step_keeps h (optTy_keeps _ t _ (add_keeps _ _ _ hx))
  | abs _ _ t e ih =>
    intro acc acc' fuel fuel' x h hx
    simp only [exprTree, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a1, f1⟩, h1, h2⟩ := h
    exact ih h2 (step_keeps h1 (optTy_keeps _ t _ hx))
  | quant _ _ _ t tr e ihtr ihe =>
    intro acc acc' fuel fuel' x h hx
    simp only [exprTree, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a1, f1⟩, h1, ⟨a2, f2⟩, h2, h3⟩ := h
    exact ihe h3 (ihtr h2 (step_keeps h1 (optTy_keeps _ t _ hx)))
  | app _ f a ihf iha =>
    intro acc acc' fuel fuel' x h hx
    simp only [exprTree, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a1, f1⟩, h1, ⟨a2, f2⟩, h2, h3⟩ := h
    exact iha h3 (ihf h2 (step_keeps h1 hx))
  | ite _ c t e ihc iht ihe =>
    intro acc acc' fuel fuel' x h hx
    simp only [exprTree, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a1, f1⟩, h1, ⟨a2, f2⟩, h2, ⟨a3, f3⟩, h3, h4⟩ := h
    exact ihe h4 (iht h3 (ihc h2 (step_keeps h1 hx)))
  | eq _ a b iha ihb =>
    intro acc acc' fuel fuel' x h hx
    simp only [exprTree, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a1, f1⟩, h1, ⟨a2, f2⟩, h2, h3⟩ := h
    exact ihb h3 (iha h2 (step_keeps h1 hx))

/-- `expr` keeps the accumulator. -/
private theorem expr_keeps : Keeps expr := fun acc e x h => by
  unfold expr
  split
  · exact exprTree_keeps e ‹_› h
  · exact Std.HashSet.mem_union_of_left h

/-- `exprs` keeps the accumulator. -/
private theorem exprs_keeps : Keeps exprs := fun _ es _ h => foldl_keeps expr_keeps es _ _ h

/-- `exprOrNondet` keeps the accumulator. -/
private theorem exprOrNondet_keeps : Keeps exprOrNondet := fun acc e x h => by
  cases e with
  | det e => exact expr_keeps acc e x h
  | nondet => exact h

/-- The step of `signature` keeps the accumulator. -/
private theorem sigStep_keeps :
    Keeps (fun (acc : Acc) (p : CoreIdent × LMonoTy) => monoTy (add acc p.1.name) p.2) :=
  fun acc p x h => monoTy_keeps _ p.2 x (add_keeps acc _ x h)

/-- `signature` keeps the accumulator. -/
private theorem signature_keeps : Keeps signature := fun _ sig _ h =>
  foldl_keeps sigStep_keeps sig _ _ h

/-- `signature acc sig` holds the internal name of every parameter of `sig`. -/
private theorem mem_signature {sig : List (CoreIdent × LMonoTy)} {y : CoreIdent}
    (hy : y ∈ sig.map Prod.fst) (hin : Strata.Name.isInternal y.name = true) (acc : Acc) :
    y.name ∈ signature acc sig := by
  obtain ⟨⟨y', t⟩, hm, rfl⟩ := List.mem_map.1 hy
  exact mem_foldl sigStep_keeps (fun acc => monoTy_keeps _ t _ (mem_add hin)) sig acc hm

/-- `command` keeps the accumulator. -/
private theorem command_keeps : Keeps command := fun acc c x h => by
  rcases c with ⟨_ | _ | _ | _ | _⟩ | ⟨p, tyArgs, args, _⟩
  all_goals simp only [command]
  · exact exprOrNondet_keeps _ _ _ (ty_keeps _ _ _ (add_keeps _ _ _ h))
  · exact exprOrNondet_keeps _ _ _ (add_keeps _ _ _ h)
  · exact expr_keeps _ _ _ (add_keeps _ _ _ h)
  · exact expr_keeps _ _ _ (add_keeps _ _ _ h)
  · exact expr_keeps _ _ _ (add_keeps _ _ _ h)
  · refine foldl_keeps (fun acc a x h => ?_) args _ _
      (foldl_keeps ty_keeps _ _ _ (add_keeps _ _ _ h))
    rcases a with e | v | v
    · exact expr_keeps acc e x h
    · exact add_keeps acc _ x h
    · exact add_keeps acc _ x h

/-- `typeConstructor` keeps the accumulator. -/
private theorem typeConstructor_keeps : Keeps typeConstructor := fun acc _ x h =>
  addAll_keeps _ _ x (add_keeps acc _ x h)

mutual
/-- `stmt` keeps the accumulator. -/
private theorem stmt_keeps : ∀ (acc : Acc) (s : Statement) (x : String), x ∈ acc → x ∈ stmt acc s
  | acc, .cmd c, x, h => command_keeps acc c x h
  | acc, .block l ss _, x, h => block_keeps _ ss x (add_keeps acc l x h)
  | acc, .ite c ts es _, x, h =>
    block_keeps _ es x (block_keeps _ ts x (exprOrNondet_keeps acc c x h))
  | acc, .loop g m invs body _, x, h => by
    simp only [stmt]
    refine block_keeps _ body x (foldl_keeps (fun acc p x h => ?_) invs _ x ?_)
    · exact expr_keeps _ p.2 x (add_keeps acc p.1 x h)
    · cases m with
      | some e => exact expr_keeps _ e x (exprOrNondet_keeps acc g x h)
      | none => exact exprOrNondet_keeps acc g x h
  | acc, .exit l _, x, h => add_keeps acc l x h
/-- `block` keeps the accumulator. -/
private theorem block_keeps : ∀ (acc : Acc) (ss : List Statement) (x : String),
    x ∈ acc → x ∈ block acc ss
  | _, [], _, h => h
  | acc, s :: ss, x, h => block_keeps _ ss x (stmt_keeps acc s x h)
end

mutual
/-- `stmt` collects the internal variables the statement defines and the internal labels of its
    blocks. -/
private theorem mem_stmt : ∀ (s : Statement) {y : String}, Strata.Name.isInternal y = true →
    (y ∈ (Stmt.definedVars (P := Expression) (C := Command) s false).map (·.name) ∨
      y ∈ Block.getBlockLabels.stmtGetBlockLabels s) → ∀ acc, y ∈ stmt acc s
  | .cmd (.cmd (.init x _ _ _)), y, hin, hy, acc => by
    simp only [Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      Block.getBlockLabels.stmtGetBlockLabels] at hy
    subst hy
    exact exprOrNondet_keeps _ _ _ (ty_keeps _ _ _ (mem_add hin))
  | .cmd (.cmd (.set ..)), _, _, hy, _ | .cmd (.cmd (.assert ..)), _, _, hy, _
  | .cmd (.cmd (.assume ..)), _, _, hy, _ | .cmd (.cmd (.cover ..)), _, _, hy, _
  | .cmd (.call ..), _, _, hy, _ | .exit .., _, _, hy, _ => by
    simp [Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars,
      Cmd.definedVars, Block.getBlockLabels.stmtGetBlockLabels] at hy
  | .block l ss _, y, hin, hy, acc => by
    simp only [Stmt.definedVars, Bool.false_eq_true, ↓reduceIte,
      Block.getBlockLabels.stmtGetBlockLabels, List.mem_cons] at hy
    simp only [stmt]
    rcases hy with hy | rfl | hy
    · exact mem_block ss hin (.inl hy) _
    · exact block_keeps _ ss _ (mem_add hin)
    · exact mem_block ss hin (.inr hy) _
  | .ite c ts es _, y, hin, hy, acc => by
    simp only [Stmt.definedVars, Bool.false_eq_true, ↓reduceIte,
      Block.getBlockLabels.stmtGetBlockLabels, List.map_append, List.mem_append] at hy
    simp only [stmt]
    rcases hy with (hy | hy) | hy | hy
    · exact block_keeps _ es _ (mem_block ts hin (.inl hy) _)
    · exact mem_block es hin (.inl hy) _
    · exact block_keeps _ es _ (mem_block ts hin (.inr hy) _)
    · exact mem_block es hin (.inr hy) _
  | .loop g m invs body _, y, hin, hy, acc => by
    simp only [Stmt.definedVars, Bool.false_eq_true, ↓reduceIte,
      Block.getBlockLabels.stmtGetBlockLabels] at hy
    exact mem_block body hin hy _
/-- `block` collects the internal variables the statements define and the internal labels of
    their blocks. -/
private theorem mem_block : ∀ (ss : List Statement) {y : String}, Strata.Name.isInternal y = true →
    (y ∈ (Block.definedVars (P := Expression) (C := Command) ss false).map (·.name) ∨
      y ∈ Block.getBlockLabels ss) → ∀ acc, y ∈ block acc ss
  | [], _, _, hy, _ => by simp [Block.getBlockLabels] at hy
  | s :: ss, y, hin, hy, acc => by
    simp only [Block.definedVars, Block.getBlockLabels, List.map_append, List.mem_append] at hy
    simp only [block]
    rcases hy with (hy | hy) | hy | hy
    · exact block_keeps _ ss _ (mem_stmt s hin (.inl hy) _)
    · exact mem_block ss hin (.inl hy) _
    · exact block_keeps _ ss _ (mem_stmt s hin (.inr hy) _)
    · exact mem_block ss hin (.inr hy) _
end

/-- `body` keeps the accumulator. -/
private theorem body_keeps : Keeps body := fun acc b x h => by
  rcases b with ⟨ss, _⟩ | ⟨g, _⟩ | _
  · exact block_keeps acc ss x h
  · simp only [body]
    refine foldl_keeps (fun acc ⟨l, b⟩ x h => ?_) _ _ _ (add_keeps acc _ x h)
    have h1 := foldl_keeps command_keeps b.cmds _ x (add_keeps acc l x h)
    dsimp only
    split
    · exact add_keeps _ _ x (add_keeps _ _ x (expr_keeps _ _ x h1))
    · exact h1
    · exact add_keeps _ _ x (add_keeps _ _ x h1)
  · exact h

/-- `checks` keeps the accumulator. -/
private theorem checks_keeps : Keeps checks := fun _ cs _ h =>
  foldl_keeps (fun acc c x h => expr_keeps _ c.2.expr x (add_keeps acc c.1 x h)) cs _ _ h

/-- `function` keeps the accumulator. -/
private theorem function_keeps : Keeps function := fun acc _ x h =>
  exprs_keeps _ _ x (addAll_keeps _ _ x (monoTy_keeps _ _ x (signature_keeps _ _ x
    (addAll_keeps _ _ x (add_keeps acc _ x h)))))

/-- The accumulator that `procedure` starts its body from keeps `acc`. -/
private theorem procedure_pre_keeps (acc : Acc) (p : Procedure) (x : String) (h : x ∈ acc) :
    x ∈ checks (checks (addAll (signature (signature (addAll (add acc p.header.name.name)
      p.header.typeArgs) p.header.inputs) p.header.outputs) p.header.lemmas)
      p.spec.preconditions) p.spec.postconditions :=
  checks_keeps _ _ x (checks_keeps _ _ x (addAll_keeps _ _ x (signature_keeps _ _ x
    (signature_keeps _ _ x (addAll_keeps _ _ x (add_keeps acc _ x h))))))

/-- `procedure` keeps the accumulator. -/
private theorem procedure_keeps : Keeps procedure := fun acc p x h =>
  body_keeps _ p.body x (procedure_pre_keeps acc p x h)

/-- `datatype` keeps the accumulator. -/
private theorem datatype_keeps : Keeps datatype := fun acc d x h =>
  foldl_keeps (fun acc _ x h => signature_keeps _ _ x (add_keeps _ _ x (add_keeps acc _ x h)))
    d.constrs _ x (addAll_keeps _ _ x (add_keeps acc _ x h))

/-- `typeDecl` keeps the accumulator. -/
private theorem typeDecl_keeps : Keeps typeDecl := fun acc t x h => by
  rcases t with tc | ts | ds
  · exact typeConstructor_keeps acc tc x h
  · exact monoTy_keeps _ _ x (addAll_keeps _ _ x (add_keeps acc _ x h))
  · exact foldl_keeps datatype_keeps ds acc x h

/-- `decl` keeps the accumulator. -/
private theorem decl_keeps : Keeps decl := fun acc d x h => by
  have h0 := addAll_keeps acc (d.funcNames.map (·.name)) x h
  rcases d with ⟨t, _⟩ | ⟨a, _⟩ | ⟨l, _⟩ | ⟨n, es, _⟩ | ⟨p, _⟩ | ⟨f, _⟩ | ⟨fs, _⟩
  · exact typeDecl_keeps _ t x h0
  · exact expr_keeps _ _ x (add_keeps _ _ x h0)
  · exact expr_keeps _ _ x (addAll_keeps _ _ x (add_keeps _ _ x h0))
  · exact exprs_keeps _ _ x (add_keeps _ _ x h0)
  · exact procedure_keeps _ p x h0
  · exact function_keeps _ f x h0
  · exact foldl_keeps function_keeps fs _ x h0

/-- A name `decl` collects from one declaration of `p`, from every accumulator, is an internal
    name of `p`. -/
private theorem mem_internalNames_of_decl {p : Program} {d : Decl} {y : String}
    (hd : d ∈ p.decls) (hin : Strata.Name.isInternal y = true) (hy : ∀ acc, y ∈ decl acc d) :
    y ∈ p.internalNames := by
  unfold Program.internalNames
  exact List.mem_filter.2 ⟨Std.HashSet.mem_toList.2 (mem_foldl decl_keeps hy _ _ hd), hin⟩

/-- A name a procedure's declaration collects from every accumulator, given that `procedure`
    collects it from every accumulator. -/
private theorem mem_decl_proc {proc : Procedure} {md : Imperative.MetaData Expression} {y : String}
    (hy : ∀ acc, y ∈ procedure acc proc) (acc : Acc) : y ∈ decl acc (.proc proc md) := by
  simp only [decl]
  exact hy _

end Program.InternalNames

/-- No internal name of `p` starts with the prefix `p.freshPrefix B` chooses apart from them. -/
theorem Program.freshPrefix_free {p : Program} {B n : String} (hn : n ∈ p.internalNames) :
    n.startsWith (p.freshPrefix B) = false :=
  Strata.Name.freshPrefix_free hn

/-- The prefix `p.freshPrefix B` starts with its base `B`. -/
theorem Program.freshPrefix_prefix (p : Program) (B : String) :
    B.toList <+: (p.freshPrefix B).toList :=
  (String.startsWith_string_iff).1 (Strata.Name.freshPrefix_prefix _ _)

/-- A name starts with no prefix `p.freshPrefix B` chooses from an internal base `B` when, being
    internal, it is among the internal names of `p` (`Program.internalNames`). -/
theorem Program.startsWith_freshPrefix_false {p : Program} {B y : String}
    (hB : Strata.Name.isInternal B = true)
    (hmem : Strata.Name.isInternal y = true → y ∈ p.internalNames) :
    y.startsWith (p.freshPrefix B) = false := by
  cases hy : y.startsWith B
  · exact String.startsWith_false_of_prefix (Strata.Name.freshPrefix_prefix _ _) hy
  · refine Program.freshPrefix_free (hmem ?_)
    simp only [Strata.Name.isInternal, String.startsWith_string_iff] at hB hy ⊢
    exact hB.trans hy

open Program.InternalNames in
/-- The internal formals of a procedure of `p` are internal names of `p`. -/
theorem Program.mem_internalNames_of_formal {p : Program} {proc : Procedure}
    {md : Imperative.MetaData Expression} (hd : Decl.proc proc md ∈ p.decls) {y : Expression.Ident}
    (hy : y ∈ proc.header.inputs.keys ++ proc.header.outputs.keys)
    (hin : Strata.Name.isInternal y.name = true) : y.name ∈ p.internalNames := by
  refine mem_internalNames_of_decl hd hin (mem_decl_proc fun acc => body_keeps _ _ _ ?_)
  refine checks_keeps _ _ _ (checks_keeps _ _ _ (addAll_keeps _ _ _ ?_))
  rw [ListMap.keys_eq_map_fst, ListMap.keys_eq_map_fst] at hy
  rcases List.mem_append.1 hy with hy | hy
  · exact signature_keeps _ _ _ (mem_signature hy hin _)
  · exact mem_signature hy hin _

open Program.InternalNames in
/-- The internal variables a structured body of a procedure of `p` defines, and the internal
    labels of the blocks of that body, are internal names of `p`. -/
theorem Program.mem_internalNames_of_body {p : Program} {proc : Procedure}
    {md : Imperative.MetaData Expression} (hd : Decl.proc proc md ∈ p.decls) {ss : Statements}
    {opq : Bool} (hb : proc.body = .structured ss opq) {y : String}
    (hy : y ∈ (Imperative.Block.definedVars (P := Expression) (C := Command) ss false).map
      (·.name) ∨ y ∈ Imperative.Block.getBlockLabels ss)
    (hin : Strata.Name.isInternal y = true) : y ∈ p.internalNames := by
  refine mem_internalNames_of_decl hd hin (mem_decl_proc fun acc => ?_)
  simp only [procedure, hb, body]
  exact mem_block ss hin hy _
end Core

end -- public section
