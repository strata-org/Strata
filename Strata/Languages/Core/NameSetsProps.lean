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
import Strata.Util.PtrCacheProps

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
- `InternalNames.mem_internalNames_of_procVar` — the internal names of a program include the
  internal names of each procedure's variables: its formals, the variables its body declares,
  writes and reads, and the variables its contract reads; `mem_internalNames_of_cfgProcVar`
  for a CFG body, the variables of its commands and conditional jumps (`cfgAllVars`).
- `Program.mem_varNames_of_find?` — the formals of a procedure are among the program's variable
  names.
- `Program.mem_internalNames_of_formal`, `Program.mem_internalNames_of_body` — the internal
  formals of a procedure, and the internal variables and block labels its structured body
  defines, are internal names of the program.
- `Program.mem_internalNames_of_procName`, `Program.mem_internalNames_of_callExit` — the internal
  name of a procedure, and the internal names of the procedures its structured body calls and of
  the labels of its exits (`stmtsCallExitNames`), are internal names of the program.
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

mutual
/-- The names of the procedures a statement calls and the labels of its exits, at any depth. -/
@[expose] def stmtCallExitNames : Statement → List String
  | .cmd (.call n _ _ _) => [n]
  | .cmd (.cmd _) => []
  | .block _ ss _ => stmtsCallExitNames ss
  | .ite _ tss ess _ => stmtsCallExitNames tss ++ stmtsCallExitNames ess
  | .loop _ _ _ b _ => stmtsCallExitNames b
  | .exit l _ => [l]

/-- `stmtCallExitNames` for each statement of a list. -/
@[expose] def stmtsCallExitNames : List Statement → List String
  | [] => []
  | s :: ss => stmtCallExitNames s ++ stmtsCallExitNames ss
end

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
  | read _ v t => exact fun h hx => step_keeps h (optTy_keeps _ t _ (add_keeps _ _ _ hx))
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
  rcases c with ⟨_ | _ | _ | _ | _ | _⟩ | ⟨p, tyArgs, args, _⟩
  all_goals simp only [command]
  · exact exprOrNondet_keeps _ _ _ (ty_keeps _ _ _ (add_keeps _ _ _ h))
  · exact exprOrNondet_keeps _ _ _ (add_keeps _ _ _ h)
  · exact expr_keeps _ _ _ (add_keeps _ _ _ h)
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
  | .cmd (.cmd (.check ..)), _, _, hy, _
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

mutual
/-- `stmt` collects the internal names of the procedures the statement calls and of the labels
    of its exits. -/
private theorem mem_stmt_callExit : ∀ (s : Statement) {y : String},
    Strata.Name.isInternal y = true → y ∈ stmtCallExitNames s → ∀ acc, y ∈ stmt acc s
  | .cmd (.call n tyArgs args _), y, hin, hy, acc => by
    simp only [stmtCallExitNames, List.mem_singleton] at hy
    subst hy
    simp only [stmt, command]
    refine foldl_keeps (fun acc a x h => ?_) args _ _
      (foldl_keeps ty_keeps _ _ _ (mem_add hin))
    rcases a with e | v | v
    · exact expr_keeps acc e x h
    · exact add_keeps acc _ x h
    · exact add_keeps acc _ x h
  | .cmd (.cmd _), _, _, hy, _ => by simp [stmtCallExitNames] at hy
  | .exit l _, y, hin, hy, acc => by
    simp only [stmtCallExitNames, List.mem_singleton] at hy
    subst hy
    exact mem_add hin
  | .block l ss _, y, hin, hy, acc => mem_block_callExit ss hin hy _
  | .ite c ts es _, y, hin, hy, acc => by
    simp only [stmtCallExitNames, List.mem_append] at hy
    simp only [stmt]
    rcases hy with hy | hy
    · exact block_keeps _ es _ (mem_block_callExit ts hin hy _)
    · exact mem_block_callExit es hin hy _
  | .loop g m invs body _, y, hin, hy, acc => mem_block_callExit body hin hy _
/-- `block` collects the internal names of the procedures the statements call and of the labels
    of their exits. -/
private theorem mem_block_callExit : ∀ (ss : List Statement) {y : String},
    Strata.Name.isInternal y = true → y ∈ stmtsCallExitNames ss → ∀ acc, y ∈ block acc ss
  | [], _, _, hy, _ => by simp [stmtsCallExitNames] at hy
  | s :: ss, y, hin, hy, acc => by
    simp only [stmtsCallExitNames, List.mem_append] at hy
    simp only [block]
    rcases hy with hy | hy
    · exact block_keeps _ ss _ (mem_stmt_callExit s hin hy _)
    · exact mem_block_callExit ss hin hy _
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
/-- The name of a procedure of `p`, when internal, is an internal name of `p`. -/
theorem Program.mem_internalNames_of_procName {p : Program} {proc : Procedure}
    {md : Imperative.MetaData Expression} (hd : Decl.proc proc md ∈ p.decls)
    (hin : Strata.Name.isInternal proc.header.name.name = true) :
    proc.header.name.name ∈ p.internalNames :=
  mem_internalNames_of_decl hd hin (mem_decl_proc fun _ => body_keeps _ _ _
    (checks_keeps _ _ _ (checks_keeps _ _ _ (addAll_keeps _ _ _ (signature_keeps _ _ _
      (signature_keeps _ _ _ (addAll_keeps _ _ _ (mem_add hin))))))))

open Program.InternalNames in
/-- The internal names of the procedures a structured body of a procedure of `p` calls, and of
    the labels of its exits, are internal names of `p`. -/
theorem Program.mem_internalNames_of_callExit {p : Program} {proc : Procedure}
    {md : Imperative.MetaData Expression} (hd : Decl.proc proc md ∈ p.decls) {ss : Statements}
    {opq : Bool} (hb : proc.body = .structured ss opq) {y : String}
    (hy : y ∈ stmtsCallExitNames ss) (hin : Strata.Name.isInternal y = true) :
    y ∈ p.internalNames := by
  refine mem_internalNames_of_decl hd hin (mem_decl_proc fun acc => ?_)
  simp only [procedure, hb, body]
  exact mem_block_callExit ss hin hy _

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

/-! ## The internal names of a procedure's variables -/

namespace Core.Program.InternalNames

open Imperative Lambda

public section

/-- `Sub a b`: every name of `a` is a name of `b` (`Std.HashSet` has no subset relation).
    `Keeps f` says `Sub acc (f acc x)` for every `acc` and `x`; the `sub_` lemmas below state
    `_keeps` lemmas in this form, for chaining with `Sub.trans`. -/
private def Sub (a b : Acc) : Prop := ∀ n, n ∈ a → n ∈ b

/-- `Sub` is reflexive. -/
private theorem Sub.refl (a : Acc) : Sub a a := fun _ h => h

/-- `Sub` is transitive. -/
private theorem Sub.trans {a b c : Acc} (h1 : Sub a b) (h2 : Sub b c) : Sub a c :=
  fun n h => h2 n (h1 n h)

/-- Adding a name keeps every name already collected. -/
private theorem sub_add (acc : Acc) (n : String) : Sub acc (add acc n) := add_keeps acc n

/-- Adding a list of names keeps every name already collected. -/
private theorem sub_addAll (acc : Acc) (ns : List String) : Sub acc (addAll acc ns) :=
  addAll_keeps acc ns

/-- Collecting the names of an optional type keeps every name already collected. -/
private theorem sub_optTy (acc : Acc) : ∀ t, Sub acc (optTy acc t) := optTy_keeps acc

/-- Collecting the names of a type keeps every name already collected. -/
private theorem sub_ty (acc : Acc) : ∀ t, Sub acc (ty acc t) := ty_keeps acc

/-- The union keeps the left side. -/
private theorem sub_union_left (a b : Acc) : Sub a (a ∪ b) :=
  fun _ h => Std.HashSet.mem_union_of_left h

/-- The union keeps the right side. -/
private theorem sub_union_right (a b : Acc) : Sub b (a ∪ b) :=
  fun _ h => Std.HashSet.mem_union_of_right h

/-- The internal names of an expression's free variables are among its names. -/
private theorem mem_exprNames : ∀ (e : Expression.Expr) (x : CoreIdent),
    x ∈ LExpr.LExpr.getVars e → Strata.Name.isInternal x.name = true → x.name ∈ exprNames e
  | .const _ _, _, h, _ => by simp at h
  | .bvar _ _, _, h, _ => by simp at h
  | .op _ _ _, _, h, _ => by simp at h
  | .read _ y t, x, h, hi => by
    simp only [LExpr.LExpr.getVars.eq_4, LocShape.vars_identifier, LocShape.children_identifier,
      List.attach_nil, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
      or_false] at h
    subst h
    unfold exprNames
    exact sub_optTy _ _ _ (mem_add hi)
  | .abs _ _ t e, x, h, hi => by
    unfold exprNames
    rw [LExpr.LExpr.getVars] at h
    exact sub_union_right _ _ _ (mem_exprNames e x h hi)
  | .quant _ _ _ t tr e, x, h, hi => by
    unfold exprNames
    simp only [LExpr.LExpr.getVars, List.mem_append] at h
    rcases h with h | h
    · exact sub_union_left _ _ _ (sub_union_right _ _ _ (mem_exprNames tr x h hi))
    · exact sub_union_right _ _ _ (mem_exprNames e x h hi)
  | .app _ f a, x, h, hi => by
    unfold exprNames
    simp only [LExpr.LExpr.getVars, List.mem_append] at h
    rcases h with h | h
    · exact sub_union_left _ _ _ (mem_exprNames f x h hi)
    · exact sub_union_right _ _ _ (mem_exprNames a x h hi)
  | .ite _ c t e, x, h, hi => by
    unfold exprNames
    simp only [LExpr.LExpr.getVars, List.mem_append] at h
    rcases h with (h | h) | h
    · exact sub_union_left _ _ _ (sub_union_left _ _ _ (mem_exprNames c x h hi))
    · exact sub_union_left _ _ _ (sub_union_right _ _ _ (mem_exprNames t x h hi))
    · exact sub_union_right _ _ _ (mem_exprNames e x h hi)
  | .eq _ a b, x, h, hi => by
    unfold exprNames
    simp only [LExpr.LExpr.getVars, List.mem_append] at h
    rcases h with h | h
    · exact sub_union_left _ _ _ (mem_exprNames a x h hi)
    · exact sub_union_right _ _ _ (mem_exprNames b x h hi)

/-- Adding a name to more names gives more names. -/
private theorem add_mono {a b : Acc} (h : Sub a b) (n : String) : Sub (add a n) (add b n) := by
  intro m hm
  unfold add at hm ⊢
  split
  · rename_i hi
    simp only [hi, ↓reduceIte] at hm
    rcases Std.HashSet.mem_insert.1 hm with hm | hm
    · exact Std.HashSet.mem_insert.2 (Or.inl hm)
    · exact Std.HashSet.mem_insert.2 (Or.inr (h m hm))
  · rename_i hi
    simp only [hi, Bool.false_eq_true, ↓reduceIte] at hm
    exact h m hm

mutual
/-- Collecting a monotype's names into more names gives more names. -/
private theorem monoTy_mono {a b : Acc} (h : Sub a b) : ∀ t, Sub (monoTy a t) (monoTy b t)
  | .ftvar n => by unfold monoTy; exact add_mono h n
  | .tcons n args => by unfold monoTy; exact monoTys_mono (add_mono h n) args
  | .bitvec _ => by unfold monoTy; exact h
/-- Collecting monotypes' names into more names gives more names. -/
private theorem monoTys_mono {a b : Acc} (h : Sub a b) : ∀ ts, Sub (monoTys a ts) (monoTys b ts)
  | [] => by unfold monoTys; exact h
  | t :: ts => by unfold monoTys; exact monoTys_mono (monoTy_mono h t) ts
end

/-- Collecting an annotation's names into more names gives more names. -/
private theorem optTy_mono {a b : Acc} (h : Sub a b) : ∀ t, Sub (optTy a t) (optTy b t)
  | some t => by unfold optTy; exact monoTy_mono h t
  | none => by unfold optTy; exact h

/-- The empty set is below every set. -/
private theorem sub_empty (a : Acc) : Sub {} a := fun _ h => absurd h Std.HashSet.not_mem_empty

/-- A union below a set has both sides below it. -/
private theorem union_sub {a b c : Acc} (ha : Sub a c) (hb : Sub b c) : Sub (a ∪ b) c := by
  intro n hn
  rcases Std.HashSet.mem_union_iff.1 hn with hn | hn
  · exact ha n hn
  · exact hb n hn

/-- A step of fuel leaves the names alone. -/
private theorem step_eq {fuel : Nat} {acc a : Acc} {f : Nat}
    (h : exprTree.step fuel acc = some (a, f)) : a = acc := by
  unfold exprTree.step at h
  split at h
  · cases h
  · cases h; rfl

/-- Collecting the sorts of a list into more names gives more names. -/
private theorem sorts_mono {a b : Acc} (h : Sub a b) (ss : List LSort) :
    Sub (sorts a ss) (sorts b ss) := by
  unfold sorts
  induction ss generalizing a b with
  | nil => exact h
  | cons s ss ih => exact ih (monoTy_mono h _)

/-- Collecting the names of a constant keeps every name already collected. -/
private theorem sub_const (acc : Acc) : ∀ c, Sub acc (const acc c) := const_keeps acc

mutual
/-- Collecting a constant's names into more names gives more names. -/
private theorem const_mono {a b : Acc} (h : Sub a b) : ∀ c, Sub (const a c) (const b c)
  | .intConst _ | .strConst _ _ | .rationalConst _ | .bitvecConst _ _ | .boolConst _ => by
    unfold const; exact h
  | .mapConst k v d ⟨es⟩ => by
    unfold const
    exact constEntries_mono (const_mono (monoTy_mono (monoTy_mono h _) _) d) es
  | .sequenceConst s ⟨es⟩ => by
    unfold const; exact constElems_mono (monoTy_mono h _) es
  | .dataConst n as s ⟨es⟩ => by
    unfold const; exact constElems_mono (sorts_mono (monoTy_mono (add_mono h n) _) as) es
/-- Collecting the names of map entries into more names gives more names. -/
private theorem constEntries_mono {a b : Acc} (h : Sub a b) :
    ∀ es, Sub (constEntries a es) (constEntries b es)
  | [] => by unfold constEntries; exact h
  | (x, y) :: rest => by
    unfold constEntries; exact constEntries_mono (const_mono (const_mono h x) y) rest
/-- Collecting the names of constants into more names gives more names. -/
private theorem constElems_mono {a b : Acc} (h : Sub a b) :
    ∀ es, Sub (constElems a es) (constElems b es)
  | [] => by unfold constElems; exact h
  | x :: rest => by unfold constElems; exact constElems_mono (const_mono h x) rest
end

/-- **The tree walk collects the expression's names**, keeping those collected before. -/
private theorem exprTree_sub :
    ∀ (e : Expression.Expr) (acc : Acc) (fuel : Nat) (acc' : Acc) (f : Nat),
    exprTree acc fuel e = some (acc', f) → Sub acc acc' ∧ Sub (exprNames e) acc'
  | .const _ c, acc, fuel, acc', f, h => by
    unfold exprTree at h
    obtain rfl := step_eq h
    exact ⟨sub_const _ _, by unfold exprNames; exact const_mono (sub_empty _) _⟩
  | .bvar _ _, acc, fuel, acc', f, h => by
    unfold exprTree at h
    obtain rfl := step_eq h
    exact ⟨Sub.refl _, by unfold exprNames; exact sub_empty _⟩
  | .op _ o t, acc, fuel, acc', f, h => by
    unfold exprTree at h
    obtain rfl := step_eq h
    exact ⟨(sub_add _ _).trans (sub_optTy _ _), by
      unfold exprNames; exact optTy_mono (add_mono (sub_empty _) _) _⟩
  | .read _ x t, acc, fuel, acc', f, h => by
    unfold exprTree at h
    obtain rfl := step_eq h
    exact ⟨(sub_add _ _).trans (sub_optTy _ _), by
      unfold exprNames; exact optTy_mono (add_mono (sub_empty _) _) _⟩
  | .abs _ _ t e, acc, fuel, acc', f, h => by
    unfold exprTree at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a1, f1⟩, h1, h⟩ := h
    obtain rfl := step_eq h1
    obtain ⟨h2, h3⟩ := exprTree_sub e _ _ _ _ h
    refine ⟨((sub_optTy _ _).trans h2), ?_⟩
    unfold exprNames
    exact union_sub ((optTy_mono (sub_empty acc) t).trans h2) h3
  | .quant _ _ _ t tr e, acc, fuel, acc', f, h => by
    unfold exprTree at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a1, f1⟩, h1, ⟨a2, f2⟩, h2, h⟩ := h
    obtain rfl := step_eq h1
    obtain ⟨h2a, h2b⟩ := exprTree_sub tr _ _ _ _ h2
    obtain ⟨h3a, h3b⟩ := exprTree_sub e _ _ _ _ h
    refine ⟨((sub_optTy _ _).trans h2a).trans h3a, ?_⟩
    unfold exprNames
    exact union_sub (union_sub (((optTy_mono (sub_empty acc) t).trans h2a).trans h3a)
      (h2b.trans h3a)) h3b
  | .app _ fn a, acc, fuel, acc', f, h => by
    unfold exprTree at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a1, f1⟩, h1, ⟨a2, f2⟩, h2, h⟩ := h
    obtain rfl := step_eq h1
    obtain ⟨h2a, h2b⟩ := exprTree_sub fn _ _ _ _ h2
    obtain ⟨h3a, h3b⟩ := exprTree_sub a _ _ _ _ h
    refine ⟨h2a.trans h3a, ?_⟩
    unfold exprNames
    exact union_sub (h2b.trans h3a) h3b
  | .ite _ c t e, acc, fuel, acc', f, h => by
    unfold exprTree at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a1, f1⟩, h1, ⟨a2, f2⟩, h2, ⟨a3, f3⟩, h3, h⟩ := h
    obtain rfl := step_eq h1
    obtain ⟨h2a, h2b⟩ := exprTree_sub c _ _ _ _ h2
    obtain ⟨h3a, h3b⟩ := exprTree_sub t _ _ _ _ h3
    obtain ⟨h4a, h4b⟩ := exprTree_sub e _ _ _ _ h
    refine ⟨(h2a.trans h3a).trans h4a, ?_⟩
    unfold exprNames
    exact union_sub (union_sub ((h2b.trans h3a).trans h4a) (h3b.trans h4a)) h4b
  | .eq _ a b, acc, fuel, acc', f, h => by
    unfold exprTree at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a1, f1⟩, h1, ⟨a2, f2⟩, h2, h⟩ := h
    obtain rfl := step_eq h1
    obtain ⟨h2a, h2b⟩ := exprTree_sub a _ _ _ _ h2
    obtain ⟨h3a, h3b⟩ := exprTree_sub b _ _ _ _ h
    refine ⟨h2a.trans h3a, ?_⟩
    unfold exprNames
    exact union_sub (h2b.trans h3a) h3b

/-- **Collecting an expression's names** keeps those collected before and adds its own. -/
private theorem expr_sub (acc : Acc) (e : Expression.Expr) :
    Sub acc (expr acc e) ∧ Sub (exprNames e) (expr acc e) := by
  unfold expr
  split
  · rename_i acc' f h
    exact exprTree_sub e acc _ acc' f h
  · refine ⟨sub_union_left _ _, ?_⟩
    rw [Strata.PtrCache.run'_output_eq]
    exact sub_union_right _ _

/-- A fold whose every step keeps the names collected so far keeps them too. -/
private theorem foldl_sub {β : Type} (f : Acc → β → Acc) (hf : ∀ a b, Sub a (f a b)) :
    ∀ (l : List β) (a : Acc), Sub a (l.foldl f a) := foldl_keeps hf

/-- Collecting the names of an expression or `*` keeps every name already collected. -/
private theorem sub_exprOrNondet (acc : Acc) : ∀ e, Sub acc (exprOrNondet acc e) :=
  exprOrNondet_keeps acc

/-- Collecting a right-hand side's names collects its variables' internal names. -/
private theorem mem_exprOrNondet {acc : Acc} {x : CoreIdent} :
    ∀ {e : ExprOrNondet Expression}, x ∈ e.getVars → Strata.Name.isInternal x.name = true →
      x.name ∈ exprOrNondet acc e
  | .det e, h, hi => by
    unfold exprOrNondet
    exact (expr_sub acc e).2 _ (mem_exprNames e x h hi)
  | .nondet, h, _ => by cases h

/-- Collecting a call's arguments keeps what was collected. -/
private theorem sub_callArg (acc : Acc) (a : CallArg Expression) :
    Sub acc (match a with
      | .inArg e => expr acc e
      | .inoutArg x | .outArg x => add acc x.name) := by
  cases a with
  | inArg e => exact (expr_sub acc e).1
  | inoutArg x => exact sub_add _ _
  | outArg x => exact sub_add _ _

/-- **Collecting a command's names collects the internal names of the variables it declares,
    writes and reads.** -/
private theorem mem_command (acc : Acc) : ∀ (c : Command) (x : CoreIdent),
    x ∈ HasVarsImp.definedVars (P := Expression) c false ++
      HasVarsImp.modifiedVars (P := Expression) c ++ HasVarsImp.readVars (P := Expression) c →
    Strata.Name.isInternal x.name = true → x.name ∈ command acc c
  | .cmd (.init y t e _), x, h, hi => by
    unfold command
    simp only [HasVarsImp.definedVars, HasVarsImp.modifiedVars, HasVarsImp.readVars,
      CmdExt.definedVars, CmdExt.modifiedVars, CmdExt.readVars, Cmd.definedVars,
      Cmd.modifiedVars, Cmd.getVars, List.append_nil, List.mem_append,
      List.mem_singleton] at h
    rcases h with rfl | h
    · exact sub_exprOrNondet _ _ _ (sub_ty _ _ _ (mem_add hi))
    · exact mem_exprOrNondet h hi
  | .cmd (.set y e _), x, h, hi => by
    unfold command
    simp only [HasVarsImp.definedVars, HasVarsImp.modifiedVars, HasVarsImp.readVars,
      CmdExt.definedVars, CmdExt.modifiedVars, CmdExt.readVars, Cmd.definedVars,
      Cmd.modifiedVars, Cmd.getVars, List.nil_append, List.mem_append,
      Expression.locVars_eq, List.mem_singleton] at h
    rcases h with rfl | h
    · exact sub_exprOrNondet _ _ _ (mem_add hi)
    · exact mem_exprOrNondet h hi
  | .cmd (.assert l b _), x, h, hi | .cmd (.check l b _), x, h, hi
  | .cmd (.assume l b _), x, h, hi | .cmd (.cover l b _), x, h, hi => by
    unfold command
    simp only [HasVarsImp.definedVars, HasVarsImp.modifiedVars, HasVarsImp.readVars,
      CmdExt.definedVars, CmdExt.modifiedVars, CmdExt.readVars, Cmd.definedVars,
      Cmd.modifiedVars, Cmd.getVars, List.nil_append] at h
    exact (expr_sub _ b).2 _ (mem_exprNames b x h hi)
  | .call p tyArgs args _, x, h, hi => by
    unfold command
    simp only [HasVarsImp.definedVars, HasVarsImp.modifiedVars, HasVarsImp.readVars,
      CmdExt.definedVars, CmdExt.modifiedVars, CmdExt.readVars, List.nil_append,
      List.mem_append, CallArg.getLhs, Calls.getInputExprs, List.mem_filterMap,
      List.mem_flatMap] at h
    rcases h with ⟨a, ha, hx⟩ | ⟨e, ⟨a, ha, he⟩, hx⟩
    · cases a with
      | inArg _ => cases hx
      | inoutArg y =>
        cases hx
        exact mem_foldl sub_callArg (a := .inoutArg x) (fun _ => mem_add hi) _ _ ha
      | outArg y =>
        cases hx
        exact mem_foldl sub_callArg (a := .outArg x) (fun _ => mem_add hi) _ _ ha
    · cases a with
      | inArg e' =>
        cases he
        exact mem_foldl sub_callArg (a := .inArg e)
          (fun a => (expr_sub a e).2 _ (mem_exprNames e x hx hi)) _ _ ha
      | inoutArg y =>
        cases he
        have : x = y := by simpa [HasFvars.getFvars, HasFvar.mkFvar, LExpr.LExpr.getVars] using hx
        subst this
        exact mem_foldl sub_callArg (a := .inoutArg x) (fun _ => mem_add hi) _ _ ha
      | outArg _ => cases he

/-- The variables a statement declares (at any depth), writes and reads. -/
private def stmtVars (s : Statement) : List CoreIdent :=
  Stmt.definedVars s false ++ Stmt.modifiedVars s ++ Stmt.getVars s

/-- The variables a statement list declares (at any depth), writes and reads. -/
@[expose] def blockAllVars (ss : List Statement) : List CoreIdent :=
  Block.definedVars ss false ++ Block.modifiedVars ss ++ Block.getVars ss

/-- The variables the commands of the blocks of a CFG declare, write and read, and the variables
    its conditional jumps read: the variables of `HasVarsImp` of the CFG, block by block, without
    those its blocks' loop invariants read, since the internal names of a CFG body
    (`InternalNames.body`) do not include its metadata. -/
@[expose] def cfgAllVars (g : Core.DetCFG) : List CoreIdent :=
  g.blocks.flatMap fun (_, b) =>
    b.cmds.flatMap (fun c => HasVarsImp.definedVars (P := Expression) c false ++
      HasVarsImp.modifiedVars (P := Expression) c ++ HasVarsImp.readVars (P := Expression) c) ++
    match b.transfer with
    | .condGoto e _ _ _ => HasFvars.getFvars (P := Expression) e
    | .finish _ | .nondetGoto .. => []

/-- Collecting a loop's invariants keeps what was collected. -/
private theorem sub_invs (acc : Acc) (invs : List (String × Expression.Expr)) :
    Sub acc (invs.foldl (fun acc (l, e) => expr (add acc l) e) acc) :=
  foldl_sub _ (fun a p => (sub_add a p.1).trans (expr_sub _ p.2).1) invs acc

/-- Collecting the names of a block keeps every name already collected. -/
private theorem sub_block (acc : Acc) : ∀ ss, Sub acc (block acc ss) := block_keeps acc

mutual
/-- **Collecting a statement's names collects the internal names of the variables it
    declares, writes and reads.** -/
private theorem mem_stmt_allVars (acc : Acc) : ∀ (s : Statement) (x : CoreIdent), x ∈ stmtVars s →
    Strata.Name.isInternal x.name = true → x.name ∈ stmt acc s
  | .cmd c, x, h, hi => by
    unfold stmt
    refine mem_command acc c x ?_ hi
    simpa [stmtVars, Stmt.definedVars, Stmt.modifiedVars, Stmt.getVars] using h
  | .block l ss _, x, h, hi => by
    unfold stmt
    refine mem_block_allVars _ ss x ?_ hi
    simpa [stmtVars, blockAllVars, Stmt.definedVars, Stmt.modifiedVars, Stmt.getVars] using h
  | .ite c ts es _, x, h, hi => by
    unfold stmt
    have hc : x ∈ c.getVars ∨ x ∈ blockAllVars ts ∨ x ∈ blockAllVars es := by
      simp only [stmtVars, Stmt.definedVars, Stmt.modifiedVars, Stmt.getVars,
        Bool.false_eq_true, ↓reduceIte, List.mem_append] at h
      rcases h with ((h | h) | (h | h)) | ((h | h) | h) <;> simp [blockAllVars, h]
    rcases hc with h | h | h
    · exact sub_block _ es _ (sub_block _ ts _ (mem_exprOrNondet h hi))
    · exact sub_block _ es _ (mem_block_allVars _ ts x h hi)
    · exact mem_block_allVars _ es x h hi
  | .loop g m invs body _, x, h, hi => by
    unfold stmt
    dsimp only
    have hc : x ∈ g.getVars ∨ x ∈ (m.map HasFvars.getFvars).getD [] ∨
        x ∈ invs.flatMap (fun lp => HasFvars.getFvars (P := Expression) lp.2) ∨
        x ∈ blockAllVars body := by
      simp only [stmtVars, Stmt.definedVars, Stmt.modifiedVars, Stmt.getVars,
        Bool.false_eq_true, ↓reduceIte, List.mem_append] at h
      rcases h with (h | h) | (((h | h) | h) | h) <;> simp [blockAllVars, h]
    have hm : ∀ a : Acc, Sub a (match m with | some e => expr a e | none => a) := by
      intro a
      cases m with
      | some e => exact (expr_sub a e).1
      | none => exact Sub.refl _
    rcases hc with h | h | h | h
    · exact sub_block _ body _ (sub_invs _ invs _ (hm _ _ (mem_exprOrNondet h hi)))
    · cases m with
      | none => cases h
      | some e =>
        exact sub_block _ body _ (sub_invs _ invs _
          ((expr_sub _ e).2 _ (mem_exprNames e x h hi)))
    · obtain ⟨lp, hlp, hx⟩ := List.mem_flatMap.1 h
      exact sub_block _ body _ (mem_foldl
        (fun a p => (sub_add a p.1).trans (expr_sub _ p.2).1) (a := lp)
        (fun a => (expr_sub _ lp.2).2 _ (mem_exprNames lp.2 x hx hi)) invs _ hlp)
    · exact mem_block_allVars _ body x h hi
  | .exit l _, x, h, _ => by
    simp [stmtVars, Stmt.definedVars, Stmt.modifiedVars, Stmt.getVars] at h
/-- Collecting a statement list's names collects the internal names of its variables. -/
private theorem mem_block_allVars (acc : Acc) : ∀ (ss : List Statement) (x : CoreIdent),
    x ∈ blockAllVars ss →
    Strata.Name.isInternal x.name = true → x.name ∈ block acc ss
  | [], x, h, _ => by simp [blockAllVars, Block.definedVars, Block.modifiedVars, Block.getVars] at h
  | s :: ss, x, h, hi => by
    unfold block
    simp only [blockAllVars, Block.definedVars, Block.modifiedVars, Block.getVars,
      List.mem_append] at h
    rcases h with ((h | h) | (h | h)) | (h | h)
    · exact sub_block _ ss _ (mem_stmt_allVars acc s x (by simp [stmtVars, h]) hi)
    · exact mem_block_allVars _ ss x (by simp [blockAllVars, h]) hi
    · exact sub_block _ ss _ (mem_stmt_allVars acc s x (by simp [stmtVars, h]) hi)
    · exact mem_block_allVars _ ss x (by simp [blockAllVars, h]) hi
    · exact sub_block _ ss _ (mem_stmt_allVars acc s x (by simp [stmtVars, h]) hi)
    · exact mem_block_allVars _ ss x (by simp [blockAllVars, h]) hi
end

/-- Collecting the names of a signature keeps every name already collected. -/
private theorem sub_signature (acc : Acc) (sig : List (CoreIdent × LMonoTy)) :
    Sub acc (signature acc sig) := signature_keeps acc sig

/-- Collecting the names of a procedure's checks keeps every name already collected. -/
private theorem sub_checks (acc : Acc) (cs : List (String × Procedure.Check)) :
    Sub acc (checks acc cs) := checks_keeps acc cs

/-- Collecting contract clauses' names collects their variables' internal names. -/
private theorem mem_checks (acc : Acc) (cs : List (String × Procedure.Check)) {x : CoreIdent}
    (h : x ∈ (cs.map (·.2.expr)).flatMap (HasFvars.getFvars (P := Expression)))
    (hi : Strata.Name.isInternal x.name = true) : x.name ∈ checks acc cs := by
  unfold checks
  obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 h
  obtain ⟨⟨l, c⟩, hc, rfl⟩ := List.mem_map.1 he
  exact mem_foldl (fun a p => (sub_add a p.1).trans (expr_sub _ p.2.expr).1) (a := (l, c))
    (fun a => (expr_sub _ c.expr).2 _ (mem_exprNames c.expr x hx hi)) cs acc hc

/-- **Collecting a procedure's names collects the internal names of its variables**: its
    formals, the variables its structured body declares, writes and reads, and the variables
    its contract reads. -/
private theorem mem_procedure (acc : Acc) (q : Procedure) {ss : List Statement} {opq : Bool}
    (hb : q.body = .structured ss opq) {x : CoreIdent}
    (h : x ∈ q.header.inputs.keys ∨ x ∈ q.header.outputs.keys ∨ x ∈ blockAllVars ss ∨
      x ∈ (q.spec.preconditions.values.map Imperative.Check.expr).flatMap
        (HasFvars.getFvars (P := Expression)) ∨
      x ∈ (q.spec.postconditions.values.map Imperative.Check.expr).flatMap
        (HasFvars.getFvars (P := Expression)))
    (hi : Strata.Name.isInternal x.name = true) : x.name ∈ procedure acc q := by
  unfold procedure
  dsimp only
  have hval : ∀ (m : ListMap CoreLabel Procedure.Check),
      m.values.map Imperative.Check.expr = (m.toList.map (·.2.expr)) := by
    intro m
    rw [ListMap.values_eq_map_snd]
    exact List.map_map
  have hkeys : ∀ (m : ListMap CoreIdent LMonoTy), m.keys = m.toList.map (·.1) := by
    intro m
    exact ListMap.keys_eq_map_fst m
  rw [hb]
  unfold body
  rcases h with h | h | h | h | h
  · rw [hkeys] at h
    exact sub_block _ ss _ (sub_checks _ _ _ (sub_checks _ _ _ (sub_addAll _ _ _
      (sub_signature _ _ _ (mem_signature h hi _)))))
  · rw [hkeys] at h
    exact sub_block _ ss _ (sub_checks _ _ _ (sub_checks _ _ _ (sub_addAll _ _ _
      (mem_signature h hi _))))
  · exact mem_block_allVars _ ss x h hi
  · rw [hval] at h
    exact sub_block _ ss _ (sub_checks _ _ _ (mem_checks _ _ h hi))
  · rw [hval] at h
    exact sub_block _ ss _ (mem_checks _ _ h hi)

/-- **The internal names of a program include those of each procedure's variables** with a
    structured body: its formals, the variables its body declares, writes and reads, and the
    variables its contract reads. -/
theorem mem_internalNames_of_procVar {p : Program} {q : Procedure} {md : MetaData Expression}
    (hmem : Decl.proc q md ∈ p.decls) {ss : List Statement} {opq : Bool}
    (hb : q.body = .structured ss opq) {x : CoreIdent}
    (h : x ∈ q.header.inputs.keys ∨ x ∈ q.header.outputs.keys ∨ x ∈ blockAllVars ss ∨
      x ∈ (q.spec.preconditions.values.map Imperative.Check.expr).flatMap
        (HasFvars.getFvars (P := Expression)) ∨
      x ∈ (q.spec.postconditions.values.map Imperative.Check.expr).flatMap
        (HasFvars.getFvars (P := Expression)))
    (hi : Strata.Name.isInternal x.name = true) : x.name ∈ p.internalNames :=
  mem_internalNames_of_decl hmem hi (mem_decl_proc fun acc => mem_procedure acc q hb h hi)

/-- Every internal name of a variable in `cfgAllVars g` is among the names collected from the
    CFG body `g` (`body acc (.cfg g o)`). -/
private theorem mem_cfg_allVars (acc : Acc) (g : Core.DetCFG) (o : Bool) {x : CoreIdent}
    (h : x ∈ cfgAllVars g) (hi : Strata.Name.isInternal x.name = true) :
    x.name ∈ body acc (.cfg g o) := by
  unfold cfgAllVars at h
  obtain ⟨⟨l, ⟨cmds, tr, bmd⟩⟩, hlb, hx⟩ := List.mem_flatMap.1 h
  simp only [body]
  refine mem_foldl (fun acc lb x h => ?_) (a := (l, ⟨cmds, tr, bmd⟩)) (fun acc => ?_) _ _ hlb
  · obtain ⟨l, b⟩ := lb
    have h1 := foldl_keeps command_keeps b.cmds _ x (add_keeps acc l x h)
    dsimp only
    split
    · exact add_keeps _ _ x (add_keeps _ _ x (expr_keeps _ _ x h1))
    · exact h1
    · exact add_keeps _ _ x (add_keeps _ _ x h1)
  · dsimp only at hx ⊢
    have hcs : ∀ acc, (∃ c ∈ cmds, x ∈ HasVarsImp.definedVars (P := Expression) c false ++
        HasVarsImp.modifiedVars (P := Expression) c ++ HasVarsImp.readVars (P := Expression) c) →
        x.name ∈ cmds.foldl command acc := fun acc ⟨c, hc, hx⟩ =>
      mem_foldl command_keeps (fun acc => mem_command acc c x hx hi) cmds acc hc
    rcases tr with ⟨e | _, lt, lf, md⟩ | md <;> dsimp only at hx ⊢ <;>
      rcases List.mem_append.1 hx with hx | hx
    · exact add_keeps _ _ _ (add_keeps _ _ _ (expr_keeps _ _ _ (hcs _ (List.mem_flatMap.1 hx))))
    · exact add_keeps _ _ _ (add_keeps _ _ _ ((expr_sub _ e).2 _ (mem_exprNames e x hx hi)))
    · exact add_keeps _ _ _ (add_keeps _ _ _ (hcs _ (List.mem_flatMap.1 hx)))
    · cases hx
    · exact hcs _ (List.mem_flatMap.1 hx)
    · cases hx

/-- **The internal names of a program include the internal names of the variables of a
    procedure with a CFG body**: its formals, the variables the commands of its blocks declare,
    write and read, the variables its conditional jumps read, and the variables its contract
    reads. -/
theorem mem_internalNames_of_cfgProcVar {p : Program} {q : Procedure} {md : MetaData Expression}
    (hmem : Decl.proc q md ∈ p.decls) {g : Core.DetCFG} {o : Bool}
    (hb : q.body = .cfg g o) {x : CoreIdent}
    (h : x ∈ q.header.inputs.keys ∨ x ∈ q.header.outputs.keys ∨ x ∈ cfgAllVars g ∨
      x ∈ (q.spec.preconditions.values.map Imperative.Check.expr).flatMap
        (HasFvars.getFvars (P := Expression)) ∨
      x ∈ (q.spec.postconditions.values.map Imperative.Check.expr).flatMap
        (HasFvars.getFvars (P := Expression)))
    (hi : Strata.Name.isInternal x.name = true) : x.name ∈ p.internalNames := by
  have hval : ∀ (m : ListMap CoreLabel Procedure.Check),
      m.values.map Imperative.Check.expr = (m.toList.map (·.2.expr)) := fun m => by
    rw [ListMap.values_eq_map_snd]
    exact List.map_map
  rcases h with h | h | h | h | h
  · exact Program.mem_internalNames_of_formal hmem (List.mem_append_left _ h) hi
  · exact Program.mem_internalNames_of_formal hmem (List.mem_append_right _ h) hi
  · refine mem_internalNames_of_decl hmem hi (mem_decl_proc fun acc => ?_)
    unfold procedure
    rw [hb]
    exact mem_cfg_allVars _ g o h hi
  all_goals
    refine mem_internalNames_of_decl hmem hi (mem_decl_proc fun acc => ?_)
    unfold procedure
    refine body_keeps _ _ _ ?_
    rw [hval] at h
  · exact sub_checks _ _ _ (mem_checks _ _ h hi)
  · exact mem_checks _ _ h hi

end -- public section

end Core.Program.InternalNames
