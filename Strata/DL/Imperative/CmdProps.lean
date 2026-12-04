/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Cmd
public import Strata.DL.Imperative.Stmt
public import Strata.DL.Imperative.StmtProps
public import Strata.Util.ListMap
import all Strata.DL.Imperative.Cmd

/-! # Properties of Imperative commands

Definitional equations for the generic command interfaces implemented by
`Cmd` and `CmdExt`, exact defined- and modified-variable equations for
base-command initialization and havoc, and the equational theory of the
identifier-rename definitions in `Strata.DL.Imperative.Cmd`.

Key results:
- `Cmd.hasInit_eq` / `Cmd.hasHavoc_eq` and their `CmdExt` counterparts expose
  the concrete constructors behind the generic interfaces.
- `init_cmd_definedVars` / `init_true_definedVars` characterize initialization
  targets.
- `init_modVars` / `havoc_modVars` characterize modified variables.
- `renameLookup_*` — `renameLookup`'s defining unfoldings, its identity off the
  sources, that a source lands in the targets, and injectivity under distinct
  targets.
- `substMapOf_find_*` — the substitution map returns the renamed target as an
  `fvar` on a source, and `none` off the sources.
- `Cmd.definedVars_substIdentMany` / `Cmd.modifiedVars_substIdentMany` — renaming
  leaves a command's defined (`init`) variables unchanged and maps its modified
  (`set`) variables through `renameLookup`.
- `CallArg.resultArgs_length_eq`, `CallArg.getLhs_getElem?_of_resultArgs`,
  `Calls.getInputExprs_getElem?_of_inputArgs` — how a call's result and input arguments line up
  by position with its result variables and input expressions.
- `Stmt.initVars_cmd_substIdentMany_*` — a `substIdentMany`-rewritten non-`init`
  command contributes no init vars.  These live here, with the rename lemmas they
  are built from, rather than with the general `Stmt.initVars_*` family in
  `StmtProps.lean` (the rename-free `Stmt.initVars_cmd` fact lives there).
-/

namespace Imperative

public section

/-- Base-command initialization through `HasInit` is `Cmd.init`. -/
@[simp] theorem Cmd.hasInit_eq {P : PureExpr}
    (ident : P.Ident) (ty : P.Ty) (value : ExprOrNondet P) (md : MetaData P) :
    (HasInit.init (P := P) (CmdT := Cmd P) ident ty value md) =
      Cmd.init ident ty value md :=
  rfl

/-- Base-command havoc through `HasHavoc` is a nondeterministic `Cmd.set`. -/
@[simp] theorem Cmd.hasHavoc_eq {P : PureExpr}
    (ident : P.Ident) (md : MetaData P) :
    (HasHavoc.havoc (P := P) (CmdT := Cmd P) ident md) =
      Cmd.set ident .nondet md :=
  rfl

/-- Extended-command initialization wraps the base initialization. -/
@[simp] theorem CmdExt.hasInit_eq {P : PureExpr}
    (ident : P.Ident) (ty : P.Ty) (value : ExprOrNondet P) (md : MetaData P) :
    (HasInit.init (P := P) (CmdT := CmdExt P) ident ty value md) =
      CmdExt.cmd (Cmd.init ident ty value md) :=
  rfl

/-- Extended-command havoc wraps a nondeterministic base `Cmd.set`. -/
@[simp] theorem CmdExt.hasHavoc_eq {P : PureExpr}
    (ident : P.Ident) (md : MetaData P) :
    (HasHavoc.havoc (P := P) (CmdT := CmdExt P) ident md) =
      CmdExt.cmd (Cmd.set ident .nondet md) :=
  rfl

/-- An initialization command defines exactly its target register. -/
theorem init_cmd_definedVars {P : PureExpr} [HasFvars P]
    (x : P.Ident) (ty : P.Ty) (value : ExprOrNondet P)
    (md : MetaData P) (excludeScoped : Bool) :
    HasVarsImp.definedVars (P := P)
      (HasInit.init (P := P) (CmdT := Cmd P) x ty value md)
      excludeScoped = [x] := by
  with_unfolding_all rfl

/-- An initialization statement defines exactly its target register when
scoped definitions are included. -/
theorem init_true_definedVars {P : PureExpr} [HasFvars P]
    (x : P.Ident) (ty : P.Ty) (value : ExprOrNondet P) (md : MetaData P) :
    Stmt.definedVars
      (.cmd (HasInit.init (P := P) (CmdT := Cmd P) x ty value md))
      true = [x] := by
  with_unfolding_all rfl

/-- An `init` command defines its target but does not modify an existing slot. -/
theorem init_modVars {P : PureExpr} [HasFvars P]
    (x : P.Ident) (ty : P.Ty) (value : ExprOrNondet P) (md : MetaData P) :
    HasVarsImp.modifiedVars
      (HasInit.init (P := P) (CmdT := Cmd P) x ty value md) =
        ([] : List P.Ident) := by
  with_unfolding_all rfl

/-- A `havoc` command modifies exactly its target register. -/
theorem havoc_modVars {P : PureExpr} [HasFvars P]
    (x : P.Ident) (md : MetaData P) :
    HasVarsImp.modifiedVars
      (HasHavoc.havoc (P := P) (CmdT := Cmd P) x md) = [x] := by
  with_unfolding_all rfl

variable {P : PureExpr}

/-- `renameLookup` on the empty rename list is the identity. -/
@[simp] theorem renameLookup_nil (x : P.Ident) :
    renameLookup ([] : List (P.Ident × P.Ident)) x = x := rfl

/-- `renameLookup` on a cons is the head guard, else the tail lookup. -/
theorem renameLookup_cons_expand
    (q : P.Ident × P.Ident) (rest : List (P.Ident × P.Ident)) (k : P.Ident) :
    renameLookup (q :: rest) k = if k = q.1 then q.2 else renameLookup rest k := by
  show (Map.find? (q :: rest) k).getD k = _
  rw [Map.find?]
  by_cases h : q.1 = k
  · rw [ite_eq_left h, ite_eq_left h.symm]; rfl
  · rw [ite_eq_right h, ite_eq_right (fun he : k = q.1 => h he.symm)]; rfl

/-- `renameLookup` is the identity off the sources. -/
theorem renameLookup_notin
    (subst : List (P.Ident × P.Ident)) (x : P.Ident)
    (h : x ∉ subst.map Prod.fst) :
    renameLookup subst x = x := by
  induction subst with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    obtain ⟨h_head, h_tail⟩ := h
    rw [renameLookup_cons_expand, ite_eq_right h_head]
    exact ih h_tail

/-- On a source, `renameLookup` lands in the targets. -/
theorem renameLookup_mem_target
    (subst : List (P.Ident × P.Ident)) (x : P.Ident)
    (h : x ∈ subst.map Prod.fst) :
    renameLookup subst x ∈ subst.map Prod.snd := by
  induction subst with
  | nil => simp at h
  | cons p rest ih =>
    rw [renameLookup_cons_expand]
    by_cases h_eq : x = p.1
    · simp [h_eq]
    · simp only [ite_eq_right h_eq, List.map_cons, List.mem_cons]
      refine Or.inr (ih ?_)
      simp only [List.map_cons, List.mem_cons] at h
      rcases h with h_head | h_tail
      · exact absurd h_head h_eq
      · exact h_tail

/-- With distinct targets, `renameLookup` is injective on inputs each of which is
either a source or not a target. -/
theorem renameLookup_ne_of_ne
    (subst : List (P.Ident × P.Ident))
    (h_tgt_nodup : (subst.map Prod.snd).Nodup)
    {w x : P.Ident} (hwx : w ≠ x)
    (hw : w ∈ subst.map Prod.fst ∨ w ∉ subst.map Prod.snd)
    (hx : x ∈ subst.map Prod.fst ∨ x ∉ subst.map Prod.snd) :
    renameLookup subst w ≠ renameLookup subst x := by
  induction subst with
  | nil =>
    simp only [renameLookup, Map.find?, Option.getD_none]
    exact hwx
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at h_tgt_nodup
    obtain ⟨hb_notin, h_rest_nodup⟩ := h_tgt_nodup
    rw [renameLookup_cons_expand p rest w, renameLookup_cons_expand p rest x]
    by_cases hwa : w = p.1 <;> by_cases hxa : x = p.1
    · exact absurd (hwa.trans hxa.symm) hwx
    · rw [ite_eq_left hwa, ite_eq_right hxa]
      by_cases hxf : x ∈ rest.map Prod.fst
      · have hx_mem := renameLookup_mem_target rest x hxf
        exact fun heq => hb_notin (heq ▸ hx_mem)
      · rw [renameLookup_notin rest x hxf]
        intro heq
        rcases hx with hx2 | hx2
        · simp only [List.map_cons, List.mem_cons] at hx2
          rcases hx2 with hx2 | hx2
          · exact hxa hx2
          · exact hxf hx2
        · simp only [List.map_cons, List.mem_cons, not_or] at hx2
          exact hx2.1 heq.symm
    · rw [ite_eq_right hwa, ite_eq_left hxa]
      by_cases hwf : w ∈ rest.map Prod.fst
      · have hw_mem := renameLookup_mem_target rest w hwf
        exact fun heq => hb_notin (heq ▸ hw_mem)
      · rw [renameLookup_notin rest w hwf]
        intro heq
        rcases hw with hw2 | hw2
        · simp only [List.map_cons, List.mem_cons] at hw2
          rcases hw2 with hw2 | hw2
          · exact hwa hw2
          · exact hwf hw2
        · simp only [List.map_cons, List.mem_cons, not_or] at hw2
          exact hw2.1 heq
    · rw [ite_eq_right hwa, ite_eq_right hxa]
      refine ih h_rest_nodup ?_ ?_
      · rcases hw with hwf | hwt
        · exact Or.inl (by
            simp only [List.map_cons, List.mem_cons] at hwf
            rcases hwf with h | h
            · exact absurd h hwa
            · exact h)
        · exact Or.inr (fun hc =>
            hwt (by simp only [List.map_cons, List.mem_cons]; exact Or.inr hc))
      · rcases hx with hxf | hxt
        · exact Or.inl (by
            simp only [List.map_cons, List.mem_cons] at hxf
            rcases hxf with h | h
            · exact absurd h hxa
            · exact h)
        · exact Or.inr (fun hc =>
            hxt (by simp only [List.map_cons, List.mem_cons]; exact Or.inr hc))

/-- On a source name, the rename list resolves to a target via `Map.find?`. -/
private theorem find?_eq_some_of_mem
    (subst : List (P.Ident × P.Ident)) (name : P.Ident)
    (h : name ∈ subst.map Prod.fst) :
    Map.find? subst name = some (renameLookup subst name) := by
  have hsome : ∃ w, Map.find? subst name = some w := by
    induction subst with
    | nil => simp at h
    | cons p rest ih =>
      simp only [Map.find?]
      by_cases hp : p.1 = name
      · exact ⟨p.2, by rw [ite_eq_left hp]⟩
      · rw [ite_eq_right hp]
        simp only [List.map_cons, List.mem_cons] at h
        exact ih (h.resolve_left (fun he => hp he.symm))
  obtain ⟨w, hw⟩ := hsome
  rw [hw, renameLookup, hw, Option.getD_some]

/-- On a source name, `substMapOf` returns the target as an `fvar` (first match). -/
theorem substMapOf_find_mem [HasFvar P]
    (subst : List (P.Ident × P.Ident)) (name : P.Ident)
    (h : name ∈ subst.map Prod.fst) :
    Map.find? (substMapOf subst) name = some (HasFvar.mkFvar (renameLookup subst name)) := by
  show Map.find? (Map.fmap HasFvar.mkFvar subst) name = _
  rw [Map.find?_fmap subst HasFvar.mkFvar name, find?_eq_some_of_mem subst name h,
    Option.map_some]

/-- Off the sources, `substMapOf` returns `none`. -/
theorem substMapOf_find_notin [HasFvar P]
    (subst : List (P.Ident × P.Ident)) (name : P.Ident)
    (h : name ∉ subst.map Prod.fst) :
    Map.find? (substMapOf subst) name = none := by
  have hnone : Map.find? subst name = none := by
    induction subst with
    | nil => simp [Map.find?]
    | cons p rest ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at h
      obtain ⟨h_head, h_tail⟩ := h
      simp only [Map.find?, ite_eq_right (fun he : p.1 = name => h_head he.symm)]
      exact ih h_tail
  show Map.find? (Map.fmap HasFvar.mkFvar subst) name = _
  rw [Map.find?_fmap subst HasFvar.mkFvar name, hnone, Option.map_none]

/-! ### `initVars` after a command rename -/

/-- Renaming leaves a command's defined (`init`) variables unchanged: the `init`
binder is not renamed, and no other constructor defines a variable. -/
theorem Cmd.definedVars_substIdentMany [HasSubstFvar P]
    (scope : List (P.Ident × P.Ident)) (c : Cmd P) :
    Cmd.definedVars (Cmd.substIdentMany scope c) = Cmd.definedVars c := by
  cases c <;> simp only [Cmd.substIdentMany, Cmd.definedVars]

/-- Renaming maps a command's modified (`set`) variables through `renameLookup`:
the `set` binder follows the rename, and no other constructor modifies a
variable. -/
theorem Cmd.modifiedVars_substIdentMany [HasSubstFvar P]
    (scope : List (P.Ident × P.Ident)) (c : Cmd P) :
    Cmd.modifiedVars (Cmd.substIdentMany scope c)
      = (Cmd.modifiedVars c).map (renameLookup scope) := by
  cases c <;> simp only [Cmd.substIdentMany, Cmd.modifiedVars, List.map_cons, List.map_nil]

/-- A `substIdentMany`-rewritten command with no defined vars still contributes no
init vars: renaming preserves a command's defined variables, so a command that
defines none still defines none after the rewrite. -/
theorem Stmt.initVars_cmd_substIdentMany_of_definedVars_nil [HasSubstFvar P] [HasFvars P]
    (scope : List (P.Ident × P.Ident)) (c : Cmd P) (h : Cmd.definedVars c = []) :
    Stmt.initVars (P := P) (Stmt.cmd (Cmd.substIdentMany scope c)) = [] := by
  rw [Stmt.initVars_cmd, Cmd.definedVars_substIdentMany, h]

/-- A `set` command rewritten by `substIdentMany` contributes no init vars
(`set` is not an `init`, so its `definedVars` is empty). -/
theorem Stmt.initVars_cmd_substIdentMany_set [HasSubstFvar P] [HasFvars P]
    (scope : List (P.Ident × P.Ident)) (name : P.Ident)
    (e : ExprOrNondet P) (md : MetaData P) :
    Stmt.initVars (P := P) (Stmt.cmd (Cmd.substIdentMany scope (Cmd.set name e md))) = [] :=
  Stmt.initVars_cmd_substIdentMany_of_definedVars_nil scope _ rfl

/-- An `assert` command rewritten by `substIdentMany` contributes no init vars
(`assert` is not an `init`, so its `definedVars` is empty). -/
theorem Stmt.initVars_cmd_substIdentMany_assert [HasSubstFvar P] [HasFvars P]
    (scope : List (P.Ident × P.Ident)) (label : String)
    (b : P.Expr) (md : MetaData P) :
    Stmt.initVars (P := P) (Stmt.cmd (Cmd.substIdentMany scope (Cmd.assert label b md))) = [] :=
  Stmt.initVars_cmd_substIdentMany_of_definedVars_nil scope _ rfl

/-- An `assume` command rewritten by `substIdentMany` contributes no init vars
(`assume` is not an `init`, so its `definedVars` is empty). -/
theorem Stmt.initVars_cmd_substIdentMany_assume [HasSubstFvar P] [HasFvars P]
    (scope : List (P.Ident × P.Ident)) (label : String)
    (b : P.Expr) (md : MetaData P) :
    Stmt.initVars (P := P) (Stmt.cmd (Cmd.substIdentMany scope (Cmd.assume label b md))) = [] :=
  Stmt.initVars_cmd_substIdentMany_of_definedVars_nil scope _ rfl

/-- A `cover` command rewritten by `substIdentMany` contributes no init vars
(`cover` is not an `init`, so its `definedVars` is empty). -/
theorem Stmt.initVars_cmd_substIdentMany_cover [HasSubstFvar P] [HasFvars P]
    (scope : List (P.Ident × P.Ident)) (label : String)
    (b : P.Expr) (md : MetaData P) :
    Stmt.initVars (P := P) (Stmt.cmd (Cmd.substIdentMany scope (Cmd.cover label b md))) = [] :=
  Stmt.initVars_cmd_substIdentMany_of_definedVars_nil scope _ rfl

/-- Mapping a function that fixes every expression over a guard or right-hand side changes
    nothing. -/
theorem ExprOrNondet.map_id (f : P.Expr → P.Expr) (hf : ∀ e, f e = e) (e : ExprOrNondet P) :
    e.map f = e := by
  cases e with
  | det e => simp only [ExprOrNondet.map, hf]
  | nondet => rfl

section
variable [HasFvars P]

/-- The free variables of a deterministic guard or right-hand side are those of its
    expression. -/
theorem ExprOrNondet.getVars_det (e : P.Expr) :
    (ExprOrNondet.det e).getVars = HasFvars.getFvars e := (rfl)

/-- A nondeterministic guard or right-hand side has no free variables. -/
theorem ExprOrNondet.getVars_nondet : (ExprOrNondet.nondet : ExprOrNondet P).getVars = [] := (rfl)

/-- An annotated read of a guard or right-hand side is one of its free variables. -/
theorem ExprOrNondet.mem_getVars_of_typed [HasFvar P] [LawfulHasFvars P] (e : ExprOrNondet P)
    {x : P.Ident} {ty : P.Ty} (h : (x, ty) ∈ e.getTypedVars) : x ∈ e.getVars := by
  cases e with
  | det e => exact LawfulHasFvars.mem_getFvars_of_typed _ _ _ h
  | nondet => simp [ExprOrNondet.getTypedVars] at h

/-- An annotated read of a command is one of the variables the command reads. -/
theorem Cmd.mem_getVars_of_typed [HasFvar P] [LawfulHasFvars P] (c : Cmd P) {x : P.Ident}
    {ty : P.Ty} (h : (x, ty) ∈ Cmd.getTypedVars c) : x ∈ Cmd.getVars c := by
  cases c with
  | init _ _ e _ | set _ e _ => exact ExprOrNondet.mem_getVars_of_typed e h
  | assert _ e _ | assume _ e _ | cover _ e _ =>
    exact LawfulHasFvars.mem_getFvars_of_typed _ _ _ h

end

/-! ### Call arguments -/

/-- A call has as many result arguments as result variables. -/
theorem CallArg.resultArgs_length_eq (args : List (CallArg P)) :
    (CallArg.resultArgs args).length = (CallArg.getLhs args).length := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    cases a <;> simp only [CallArg.resultArgs, CallArg.getLhs, List.filter_cons,
      List.filterMap_cons, Bool.false_eq_true, ↓reduceIte,
      List.length_cons] at ih ⊢ <;> omega

/-- A call has as many input arguments as input expressions. -/
theorem Calls.inputArgs_length_eq [HasFvar P] (args : List (CallArg P)) :
    (CallArg.inputArgs args).length = (Calls.getInputExprs args).length := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    cases a <;> simp only [CallArg.inputArgs, Calls.getInputExprs,
      List.filter_cons, List.filterMap_cons, Bool.false_eq_true, ↓reduceIte,
      List.length_cons] at ih ⊢ <;> omega

/-- A result argument that is an `inout` or `out` argument at a position names the result
    variable at that position. -/
theorem CallArg.getLhs_getElem?_of_resultArgs (args : List (CallArg P)) {k : Nat}
    {w : P.Ident}
    (h : (CallArg.resultArgs args)[k]? = some (.inoutArg w) ∨
      (CallArg.resultArgs args)[k]? = some (.outArg w)) :
    (CallArg.getLhs args)[k]? = some w := by
  induction args generalizing k with
  | nil => simp only [CallArg.resultArgs, List.filter_nil, List.getElem?_nil] at h; grind
  | cons a rest ih =>
    cases a with
    | inArg ex =>
      simp only [CallArg.resultArgs, List.filter_cons, Bool.false_eq_true,
        ↓reduceIte] at h
      simp only [CallArg.getLhs, List.filterMap_cons]
      exact ih h
    | inoutArg id =>
      simp only [CallArg.resultArgs, List.filter_cons, ↓reduceIte] at h
      simp only [CallArg.getLhs, List.filterMap_cons]
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, CallArg.inoutArg.injEq,
          reduceCtorEq, or_false] at h
        rw [h]; rfl
      | succ k =>
        have htail : (CallArg.resultArgs rest)[k]? = some (.inoutArg w) ∨
            (CallArg.resultArgs rest)[k]? = some (.outArg w) := by
          simpa only [CallArg.resultArgs, List.getElem?_cons_succ] using h
        exact ih htail
    | outArg id =>
      simp only [CallArg.resultArgs, List.filter_cons, ↓reduceIte] at h
      simp only [CallArg.getLhs, List.filterMap_cons]
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, CallArg.outArg.injEq,
          reduceCtorEq, false_or] at h
        rw [h]; rfl
      | succ k =>
        have htail : (CallArg.resultArgs rest)[k]? = some (.inoutArg w) ∨
            (CallArg.resultArgs rest)[k]? = some (.outArg w) := by
          simpa only [CallArg.resultArgs, List.getElem?_cons_succ] using h
        exact ih htail

/-- An `out` variable of a call is one of its result variables. -/
theorem CallArg.mem_getLhs_of_mem_getOutArgs {args : List (CallArg P)}
    {w : P.Ident} (hw : w ∈ CallArg.getOutArgs args) : w ∈ CallArg.getLhs args := by
  induction args with
  | nil => simp only [CallArg.getOutArgs, List.filterMap_nil, List.not_mem_nil] at hw
  | cons a rest ih =>
    cases a with
    | inArg ex =>
      simp only [CallArg.getOutArgs, List.filterMap_cons] at hw
      simp only [CallArg.getLhs, List.filterMap_cons]
      exact ih hw
    | inoutArg id =>
      simp only [CallArg.getOutArgs, List.filterMap_cons] at hw
      simp only [CallArg.getLhs, List.filterMap_cons, List.mem_cons]
      exact .inr (ih hw)
    | outArg id =>
      simp only [CallArg.getOutArgs, List.filterMap_cons, List.mem_cons] at hw
      simp only [CallArg.getLhs, List.filterMap_cons, List.mem_cons]
      rcases hw with rfl | hw
      · exact .inl rfl
      · exact .inr (ih hw)

/-- An input argument that is an `inout` argument at a position passes a reference to its
    variable at that position of the input expressions. -/
theorem Calls.getInputExprs_getElem?_of_inputArgs [HasFvar P] (args : List (CallArg P)) {i : Nat}
    {v : P.Ident} (h : (CallArg.inputArgs args)[i]? = some (.inoutArg v)) :
    (Calls.getInputExprs args)[i]? = some (HasFvar.mkFvar v) := by
  induction args generalizing i with
  | nil => simp only [CallArg.inputArgs, List.filter_nil, List.getElem?_nil, reduceCtorEq] at h
  | cons a rest ih =>
    cases a with
    | inArg ex =>
      simp only [CallArg.inputArgs, List.filter_cons, ↓reduceIte] at h
      simp only [Calls.getInputExprs, List.filterMap_cons]
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq] at h
      | succ i =>
        have htail : (CallArg.inputArgs rest)[i]? = some (.inoutArg v) := by
          simpa only [CallArg.inputArgs, List.getElem?_cons_succ] using h
        exact ih htail
    | inoutArg id =>
      simp only [CallArg.inputArgs, List.filter_cons, ↓reduceIte] at h
      simp only [Calls.getInputExprs, List.filterMap_cons]
      cases i with
      | zero =>
        obtain rfl : id = v := by
          simpa only [List.getElem?_cons_zero, Option.some.injEq, CallArg.inoutArg.injEq] using h
        rfl
      | succ i =>
        have htail : (CallArg.inputArgs rest)[i]? = some (.inoutArg v) := by
          simpa only [CallArg.inputArgs, List.getElem?_cons_succ] using h
        exact ih htail
    | outArg id =>
      simp only [CallArg.inputArgs, List.filter_cons, Bool.false_eq_true,
        ↓reduceIte] at h
      simp only [Calls.getInputExprs, List.filterMap_cons]
      exact ih h

/-- No input argument of a call is an `out` argument. -/
theorem CallArg.inputArgs_not_outArg (args : List (CallArg P)) :
    ∀ a ∈ CallArg.inputArgs args, ∀ w, a ≠ .outArg w := by
  intro a ha w hw
  subst hw
  simp [CallArg.inputArgs, List.mem_filter] at ha

/-- The input expressions of a call are those of its input arguments, position by position. -/
theorem Calls.getInputExprs_getElem? [HasFvar P] (args : List (CallArg P)) (i : Nat) :
    (Calls.getInputExprs args)[i]? = (CallArg.inputArgs args)[i]?.bind Calls.inputArgExpr := by
  have h : Calls.getInputExprs args = (CallArg.inputArgs args).filterMap Calls.inputArgExpr := by
    simp only [Calls.getInputExprs, CallArg.inputArgs]
    induction args with
    | nil => rfl
    | cons a args ih => cases a <;> simp [ih, Calls.inputArgExpr]
  rw [h]
  refine List.filterMap_getElem?_of_isSome _ _ (fun a ha => ?_) i
  cases a with
  | inArg => rfl
  | inoutArg => rfl
  | outArg w => exact absurd rfl (CallArg.inputArgs_not_outArg args _ ha w)

/-- The input expression of a call at the position of an input argument. -/
theorem Calls.getInputExprs_mem [HasFvar P] {args : List (CallArg P)} {i : Nat}
    {a : CallArg P} (ha : (CallArg.inputArgs args)[i]? = some a) {ge : P.Expr}
    (hge : Calls.inputArgExpr a = some ge) : ge ∈ Calls.getInputExprs args := by
  have h : (Calls.getInputExprs args)[i]? = some ge := by
    rw [Calls.getInputExprs_getElem?, ha]; exact hge
  exact List.mem_of_getElem? h

/-- The `out` variables of a call are those of its result arguments. -/
theorem CallArg.getOutArgs_resultArgs (args : List (CallArg P)) :
    CallArg.getOutArgs (CallArg.resultArgs args) = CallArg.getOutArgs args := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | inArg ex =>
      simp only [CallArg.resultArgs, CallArg.getOutArgs, List.filter_cons,
        List.filterMap_cons, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      exact ih
    | inoutArg id =>
      simp only [CallArg.resultArgs, CallArg.getOutArgs, List.filter_cons,
        List.filterMap_cons, ↓reduceIte] at ih ⊢
      exact ih
    | outArg id =>
      simp only [CallArg.resultArgs, CallArg.getOutArgs, List.filter_cons,
        List.filterMap_cons, ↓reduceIte] at ih ⊢
      rw [ih]

end -- public section

end Imperative
