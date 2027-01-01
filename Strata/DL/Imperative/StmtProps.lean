/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Stmt
public import Strata.DL.Util.StringGen
public import Strata.DL.Util.StringGenProps
public import Strata.DL.Imperative.CmdCallFormals
import Strata.Util.OrderedSetProps
import all Strata.DL.Imperative.Stmt
import all Strata.DL.Imperative.Cmd
import all Strata.Util.ListUtils
import all Strata.Util.ListUtilsProps

namespace Imperative

public section

variable {P : PureExpr} {C : Type}

/-! # Metatheory of the statement-language shape predicates

Equational theory for the boolean shape walkers defined in
`Strata.DL.Imperative.Stmt`. Key results, by group:

- Per-constructor decomposition lemmas for `noNondetGuards`, `loopBodyNoInits`,
  `loopHasNoInvariants`, `noMeasureLoops`, `initVars`, `exitsCoveredByBlocks`,
  and `getBlockLabels` (the `_cons_iff` / `_branch_*` / `_loop_*` / `_block_*`
  families), plus the two non-structural results `exitsCoveredByBlocks_weaken`
  (label-list monotonicity) and `all_cmd_exitsCoveredByBlocks`, and the
  soundness of the executable check, `Block.exitsCoveredByBlocks_of_check`.
- Distribution of the block-level walkers over `++`
  (`initVars`/`initTypes`/`noNondetGuards`/`loopHasNoInvariants`/`modifiedVars`/
  `noInitsAnywhere`/`loopBodyNoInits`/`getBlockLabels`_append).
- `initVars` / `noInitsAnywhere` correspondence: the `Stmt` and `Block`
  `initVars_eq_nil_of_noInitsAnywhere` theorems and their converses establish
  that the deep init-variable list is empty exactly when the syntax tree has no
  initialization; `Block.isEmpty_initVars_eq_noInitsAnywhere` gives the Boolean
  form.
- `Stmt`/`Block.mapExpr_eq_mapExprM` — the monadic `mapExprM` at the identity
  monad `Id` computes the pure `mapExpr`, so reasoning transfers between the two
  (supported by the `optionMapM_Id`/`listMapM_Id` container lemmas). Rewriting with
  `mapExpr` keeps the labels covering the exits (`Stmt`/`Block.exitsCoveredByBlocks_mapExpr`)
  and maps the commands `allCmds` checks (`Stmt`/`Block.allCmds_mapExpr`).
- The def-use bridge: `Stmt`/`Block.defined_of_mem_touchedVars` derive the flat
  `readWritesDefined` condition from the flow-sensitive `defUseWellFormed`;
  `init_defUseWellFormed` and `havoc_defUseWellFormed` provide the base-command
  constructor equations; and `Stmt`/`Block.not_defined_of_mem_definedVars` give
  the dual for names a statement list defines.
  `Strata.Languages.Core.Logic.LangDefProps` consumes both to move a
  well-formedness condition around a derivation.
- Free-variable annotations: `Stmt`/`Block.fvarTypesWellAnnotatedB_iff` show the Boolean
  checks decide `fvarTypesWellAnnotated` for an explicit typing, and
  `Block.annotsAgreeB_transport` shows that a list whose annotations agree with those of a
  list well annotated for a typing (`Block.annotsAgreeB`) is well annotated for it too, which
  lets a phase check its output's annotations against its input's.
- The variables a list reads are those its statements read (`Block.getVars_eq_flatMap`).
- Def-use well-formedness is monotone: it survives adding defined names it does not
  redeclare (`Stmt`/`Block.defUse_grow`) and declaring more functions
  (`Stmt`/`Block.defUse_declared`); `Block.noLoops_append` splits `noLoops` over `++`, and a
  loop-free statement or list has no measure (`Stmt`/`Block.measures_nil_of_noLoops`).
- Def-use well-formedness reads the declared-functions predicate only on the operators of the
  list (`Block.defUseWellFormed_congr_ops`), and every operator of a def-use well-formed list
  is declared (`Block.getOps_declared`).
- Fast checks: `Block.defUseWellFormedHashed_empty` and
  `Block.fvarTypesWellAnnotatedHashed_empty` show that the hashed checks, which keep the
  names in scope in a hash set or map and so run in time linear in a list's length, compute
  `Block.defUseWellFormed` and `Block.fvarTypesWellAnnotatedB`; the `_eq` forms
  (`Stmt`/`Block.defUseWellFormedHashed_eq`, `Stmt`/`Block.fvarTypesWellAnnotatedHashed_eq`)
  state it for any starting set or map, as the statement-level checks need;
  `Block.annotsAgreeHashed_eq` shows the hashed annotation-agreement check computes
  `Block.annotsAgreeB`.
- Per-constructor equations for `allSubstmts` (`Block.allSubstmts_nil`/`_cons`,
  `Stmt.allSubstmts_cmd`/`_exit`/`_block`/`_ite`/`_loop`): a predicate holds
  of every statement of a list, nested ones included, exactly when it holds of each
  statement and of what that statement nests.
  `Stmt.allSubstmts_self`: it holds of the statement itself.
- Per-constructor equations for `noLoops` (`Block.noLoops_nil`, `Block.noLoops_cons`,
  `Stmt.noLoops_cmd`/`_ite`/`_block`/`_loop`/`_exit`): the empty list has no
  loops, a non-empty list has no loops exactly when its head and its rest have none; a loop
  is not loop-free, and any other statement has no loops exactly when its sub-lists have none.
- Checks: a list of checks is in tree form (`Block.treeForm_of_all_isCheck`), and the checks
  and the arms of the `ite`s of a concatenation are those of its parts
  (`Block.hasCheck_append`, `Block.armsHaveChecks_append`).
- Well-scopedness: a list that passes the Boolean check `Block.wellScopedB` is well scoped
  (`Block.wellScoped_of_wellScopedB`), and the one-pass hash-set check `Block.wellScopedH`
  computes `Block.wellScopedB` (`Block.wellScopedH_eq`).
- The free-variable annotation check: `Stmt`/`Block.fvarTypesWellAnnotated_mono` (a typing
  that types every variable another types, at the same type, passes every check the other
  passes), `Block.fvarTypesWellAnnotated_of_append_left`, `Block.fvarTypesWellAnnotated_append`
  (the check of a concatenation, the second part under `Block.extendTyping`), and the `VarTyping`
  helpers `annotates_mono`/`extend_mono`, `annotates_congr`/`extend_congr` and `extend_of_not_mem`.
- `Stmt`/`Block.allSubstmts_of2`: two `allSubstmts` predicates give a third that each statement
  gets from them.
-/

/-! ### Decomposition lemmas for the structural shape predicates

Per-constructor unfolding lemmas for `noNondetGuards`, `loopBodyNoInits`,
`loopHasNoInvariants`, `noMeasureLoops`, `initVars`, `exitsCoveredByBlocks`,
and `getBlockLabels`.  They accompany the `_append` distribution lemmas
below; the transform correctness proofs consume both.  The predicates
themselves are defined in `Strata.DL.Imperative.Stmt`. -/

/-- `Block.noNondetGuards` on `s :: rest` decomposes to the conjunction. -/
theorem Block.noNondetGuards_cons_iff
    {s : Stmt P (Cmd P)} {rest : List (Stmt P (Cmd P))} :
    Block.noNondetGuards (s :: rest) = true ↔
      Stmt.noNondetGuards s = true ∧ Block.noNondetGuards rest = true := by
  simp only [Block.noNondetGuards, Bool.and_eq_true]

/-- When a deterministically guarded `.ite` has no nondeterministic guard
    anywhere, neither does its then-branch. -/
theorem Stmt.noNondetGuards_branch_then
    {g : P.Expr} {tss ess : List (Stmt P (Cmd P))} {md : MetaData P} :
    Stmt.noNondetGuards (.ite (.det g) tss ess md) = true →
    Block.noNondetGuards tss = true := by
  simp only [Stmt.noNondetGuards, Bool.and_eq_true]
  intro h
  exact h.1

/-- When a deterministically guarded `.ite` has no nondeterministic guard
    anywhere, neither does its else-branch. -/
theorem Stmt.noNondetGuards_branch_else
    {g : P.Expr} {tss ess : List (Stmt P (Cmd P))} {md : MetaData P} :
    Stmt.noNondetGuards (.ite (.det g) tss ess md) = true →
    Block.noNondetGuards ess = true := by
  simp only [Stmt.noNondetGuards, Bool.and_eq_true]
  intro h
  exact h.2

/-- When a `.loop` statement has no nondeterministic guard anywhere, neither
    does its body. -/
theorem Stmt.noNondetGuards_loop_body
    {g : ExprOrNondet P} {m : Option P.Expr}
    {is : List (String × P.Expr)} {body : List (Stmt P (Cmd P))}
    {md : MetaData P} :
    Stmt.noNondetGuards (.loop g m is body md) = true →
    Block.noNondetGuards body = true := by
  intro h
  unfold Stmt.noNondetGuards at h
  cases g with
  | det ge => simpa using h
  | nondet => simp at h

/-- The guard of a `.loop` free of nondeterministic guards is deterministic. -/
theorem Stmt.noNondetGuards_loop_guard_det
    {g : ExprOrNondet P} {m : Option P.Expr}
    {is : List (String × P.Expr)} {body : List (Stmt P (Cmd P))}
    {md : MetaData P} :
    Stmt.noNondetGuards (.loop g m is body md) = true →
    ∃ ge, g = .det ge := by
  intro h
  unfold Stmt.noNondetGuards at h
  cases g with
  | det ge => exact ⟨ge, rfl⟩
  | nondet => simp at h

theorem Block.loopBodyNoInits_cons_iff [HasFvars P]
    {s : Stmt P (Cmd P)} {rest : List (Stmt P (Cmd P))} :
    Block.loopBodyNoInits (s :: rest) = true ↔
      Stmt.loopBodyNoInits s = true ∧ Block.loopBodyNoInits rest = true := by
  simp only [Block.loopBodyNoInits, Bool.and_eq_true]

theorem Stmt.loopBodyNoInits_branch_then [HasFvars P]
    {g : ExprOrNondet P} {tss ess : List (Stmt P (Cmd P))} {md : MetaData P} :
    Stmt.loopBodyNoInits (.ite g tss ess md) = true →
    Block.loopBodyNoInits tss = true := by
  simp only [Stmt.loopBodyNoInits, Bool.and_eq_true]
  intro h; exact h.1

theorem Stmt.loopBodyNoInits_branch_else [HasFvars P]
    {g : ExprOrNondet P} {tss ess : List (Stmt P (Cmd P))} {md : MetaData P} :
    Stmt.loopBodyNoInits (.ite g tss ess md) = true →
    Block.loopBodyNoInits ess = true := by
  simp only [Stmt.loopBodyNoInits, Bool.and_eq_true]
  intro h; exact h.2

theorem Stmt.loopBodyNoInits_block_body [HasFvars P]
    {label : String} {body : List (Stmt P (Cmd P))} {md : MetaData P} :
    Stmt.loopBodyNoInits (.block label body md) = true →
    Block.loopBodyNoInits body = true := by
  simp only [Stmt.loopBodyNoInits]
  intro h; exact h

/-- A loop's body has no local variable initializations. -/
theorem Stmt.loopBodyNoInits_loop_body [HasFvars P]
    {g : ExprOrNondet P} {m : Option P.Expr}
    {is : List (String × P.Expr)} {body : List (Stmt P (Cmd P))}
    {md : MetaData P} :
    Stmt.loopBodyNoInits (.loop g m is body md) = true →
    Block.initVars body = [] := by
  simp only [Stmt.loopBodyNoInits, Bool.and_eq_true, List.isEmpty_iff]
  intro h; exact h.1

/-- The recursive `loopBodyNoInits` discharge for a loop's body. -/
theorem Stmt.loopBodyNoInits_loop_body_rec [HasFvars P]
    {g : ExprOrNondet P} {m : Option P.Expr}
    {is : List (String × P.Expr)} {body : List (Stmt P (Cmd P))}
    {md : MetaData P} :
    Stmt.loopBodyNoInits (.loop g m is body md) = true →
    Block.loopBodyNoInits body = true := by
  simp only [Stmt.loopBodyNoInits, Bool.and_eq_true]
  intro h; exact h.2

theorem Block.loopHasNoInvariants_cons_iff
    {s : Stmt P (Cmd P)} {rest : List (Stmt P (Cmd P))} :
    Block.loopHasNoInvariants (s :: rest) = true ↔
      Stmt.loopHasNoInvariants s = true ∧ Block.loopHasNoInvariants rest = true := by
  simp only [Block.loopHasNoInvariants, Bool.and_eq_true]

theorem Stmt.loopHasNoInvariants_branch_then
    {g : ExprOrNondet P} {tss ess : List (Stmt P (Cmd P))} {md : MetaData P} :
    Stmt.loopHasNoInvariants (.ite g tss ess md) = true →
    Block.loopHasNoInvariants tss = true := by
  simp only [Stmt.loopHasNoInvariants, Bool.and_eq_true]
  intro h; exact h.1

theorem Stmt.loopHasNoInvariants_branch_else
    {g : ExprOrNondet P} {tss ess : List (Stmt P (Cmd P))} {md : MetaData P} :
    Stmt.loopHasNoInvariants (.ite g tss ess md) = true →
    Block.loopHasNoInvariants ess = true := by
  simp only [Stmt.loopHasNoInvariants, Bool.and_eq_true]
  intro h; exact h.2

theorem Stmt.loopHasNoInvariants_block_body
    {label : String} {body : List (Stmt P (Cmd P))} {md : MetaData P} :
    Stmt.loopHasNoInvariants (.block label body md) = true →
    Block.loopHasNoInvariants body = true := by
  simp only [Stmt.loopHasNoInvariants]
  intro h; exact h

/-- A loop has no labeled invariants. -/
theorem Stmt.loopHasNoInvariants_loop_invs
    {g : ExprOrNondet P} {m : Option P.Expr}
    {is : List (String × P.Expr)} {body : List (Stmt P (Cmd P))}
    {md : MetaData P} :
    Stmt.loopHasNoInvariants (.loop g m is body md) = true →
    is = [] := by
  simp only [Stmt.loopHasNoInvariants, Bool.and_eq_true, List.isEmpty_iff]
  intro h; exact h.1

/-- The recursive `loopHasNoInvariants` discharge for a loop's body. -/
theorem Stmt.loopHasNoInvariants_loop_body_rec
    {g : ExprOrNondet P} {m : Option P.Expr}
    {is : List (String × P.Expr)} {body : List (Stmt P (Cmd P))}
    {md : MetaData P} :
    Stmt.loopHasNoInvariants (.loop g m is body md) = true →
    Block.loopHasNoInvariants body = true := by
  simp only [Stmt.loopHasNoInvariants, Bool.and_eq_true]
  intro h; exact h.2

theorem Block.noMeasureLoops_cons_iff
    {s : Stmt P (Cmd P)} {rest : List (Stmt P (Cmd P))} :
    Block.noMeasureLoops (s :: rest) = true ↔
      Stmt.noMeasureLoops s = true ∧ Block.noMeasureLoops rest = true := by
  simp only [Block.noMeasureLoops, Bool.and_eq_true]

theorem Stmt.noMeasureLoops_branch_then
    {g : ExprOrNondet P} {tss ess : List (Stmt P (Cmd P))} {md : MetaData P} :
    Stmt.noMeasureLoops (.ite g tss ess md) = true →
    Block.noMeasureLoops tss = true := by
  simp only [Stmt.noMeasureLoops, Bool.and_eq_true]
  intro h; exact h.1

theorem Stmt.noMeasureLoops_branch_else
    {g : ExprOrNondet P} {tss ess : List (Stmt P (Cmd P))} {md : MetaData P} :
    Stmt.noMeasureLoops (.ite g tss ess md) = true →
    Block.noMeasureLoops ess = true := by
  simp only [Stmt.noMeasureLoops, Bool.and_eq_true]
  intro h; exact h.2

theorem Stmt.noMeasureLoops_block_body
    {label : String} {body : List (Stmt P (Cmd P))} {md : MetaData P} :
    Stmt.noMeasureLoops (.block label body md) = true →
    Block.noMeasureLoops body = true := by
  simp only [Stmt.noMeasureLoops]
  intro h; exact h

/-- The recursive `noMeasureLoops` discharge for a loop's body. -/
theorem Stmt.noMeasureLoops_loop_body_rec
    {g : ExprOrNondet P} {m : Option P.Expr}
    {is : List (String × P.Expr)} {body : List (Stmt P (Cmd P))}
    {md : MetaData P} :
    Stmt.noMeasureLoops (.loop g m is body md) = true →
    Block.noMeasureLoops body = true := by
  simp only [Stmt.noMeasureLoops, Bool.and_eq_true]
  intro h; exact h.2

/-! #### Decomposition helpers for `initVars`

`Block.initVars`/`Stmt.initVars` are fully transitive: they recurse through
`.block`/`.ite`/`.loop` bodies and enumerate EVERY `.init` declaration at
every nesting depth (see the mutual definitions in `Stmt.lean`). The lemmas
below are all definitional unfoldings (`rfl`) but stated as named lemmas so
proofs can `rw` against them without unfolding the whole mutual block.
`Stmt.initVars_cmd` is the `.cmd` base case (a leaf command's init vars are its
`definedVars`); the `_loop`/`_block`/`_ite` lemmas recurse into the compound
statements. -/

/-- Nil-decomposition of `Block.initVars` (definitional; complements the
`_cons`/`_block`/`_ite`/`_loop` structural equations). -/
@[simp] theorem Block.initVars_nil {P : PureExpr} [HasFvars P] :
    Block.initVars ([] : List (Stmt P (Cmd P))) = [] := by
  simp [Block.initVars]

/-- Cons-decomposition of `Block.initVars`. -/
@[simp] theorem Block.initVars_cons {P : PureExpr} [HasFvars P]
    (s : Stmt P (Cmd P)) (ss : List (Stmt P (Cmd P))) :
    Block.initVars (s :: ss) =
      Stmt.initVars s ++ Block.initVars ss := by
  simp [Block.initVars]

/-- `Stmt.initVars` on a command is the command's `definedVars`. -/
theorem Stmt.initVars_cmd {P : PureExpr} [HasFvars P] (c : Cmd P) :
    Stmt.initVars (P := P) (Stmt.cmd c) = Cmd.definedVars c := by
  simp only [Stmt.initVars, Stmt.definedVars, HasVarsImp.definedVars]

/-- `Stmt.initVars` on `.loop` is its body's deep init list. -/
@[simp] theorem Stmt.initVars_loop {P : PureExpr} [HasFvars P]
    (g : ExprOrNondet P) (m : Option P.Expr)
    (inv : List (String × P.Expr))
    (body : List (Stmt P (Cmd P))) (md : MetaData P) :
    Stmt.initVars (.loop g m inv body md) =
      Block.initVars body := by
  simp [Stmt.initVars]

/-- `Stmt.initVars` on `.block` is its body's deep init list. -/
@[simp] theorem Stmt.initVars_block {P : PureExpr} [HasFvars P]
    (lbl : String) (ss : List (Stmt P (Cmd P))) (md : MetaData P) :
    Stmt.initVars (.block lbl ss md) =
      Block.initVars ss := by
  simp [Stmt.initVars]

/-- `Stmt.initVars` on `.ite` is the concatenation of both branches' deep
init lists. -/
@[simp] theorem Stmt.initVars_ite {P : PureExpr} [HasFvars P]
    (c : ExprOrNondet P) (tss ess : List (Stmt P (Cmd P)))
    (md : MetaData P) :
    Stmt.initVars (.ite c tss ess md) =
      Block.initVars tss ++ Block.initVars ess := by
  simp [Stmt.initVars]

theorem block_exitsCoveredByBlocks_append
    {P : PureExpr} {CmdT : Type}
    (labels : List String) (ss₁ ss₂ : List (Stmt P CmdT))
    (h₁ : Block.exitsCoveredByBlocks labels ss₁)
    (h₂ : Block.exitsCoveredByBlocks labels ss₂) :
    Block.exitsCoveredByBlocks labels (ss₁ ++ ss₂) := by
  induction ss₁ with
  | nil => exact h₂
  | cons s ss ih => exact ⟨h₁.1, ih h₁.2⟩

/-- `exitsCoveredByBlocks` is monotone in the label list: more covering labels
    can only help. -/
theorem exitsCoveredByBlocks_weaken
    {P : PureExpr} {CmdT : Type}
    (labels₁ labels₂ : List String)
    (hsub : ∀ l, l ∈ labels₁ → l ∈ labels₂) :
    (∀ (s : Stmt P CmdT),
      s.exitsCoveredByBlocks labels₁ → s.exitsCoveredByBlocks labels₂) ∧
    (∀ (ss : List (Stmt P CmdT)),
      Block.exitsCoveredByBlocks labels₁ ss →
      Block.exitsCoveredByBlocks labels₂ ss) := by
  suffices hstmt : ∀ (s : Stmt P CmdT),
      ∀ labels₁ labels₂, (∀ l, l ∈ labels₁ → l ∈ labels₂) →
        s.exitsCoveredByBlocks labels₁ → s.exitsCoveredByBlocks labels₂ by
    constructor
    · exact fun s => hstmt s labels₁ labels₂ hsub
    · intro ss
      induction ss with
      | nil => intros; trivial
      | cons s ss ih =>
        exact fun h => ⟨hstmt s _ _ hsub h.1, ih h.2⟩
  intro s
  induction s using Stmt.rec (motive_2 := fun ss =>
    ∀ labels₁ labels₂, (∀ l, l ∈ labels₁ → l ∈ labels₂) →
      Block.exitsCoveredByBlocks labels₁ ss →
      Block.exitsCoveredByBlocks labels₂ ss) with
  | cmd _ => intros; trivial
  | block l ss _ ih =>
    intro labels₁ labels₂ hsub h
    show Block.exitsCoveredByBlocks (l :: labels₂) ss
    exact ih (l :: labels₁) (l :: labels₂)
      (fun x hx => by cases hx with
        | head => exact .head _
        | tail _ hm => exact .tail _ (hsub x hm))
      h
  | ite _ tss ess _ ih_t ih_e =>
    intro labels₁ labels₂ hsub h
    exact ⟨ih_t labels₁ labels₂ hsub h.1, ih_e labels₁ labels₂ hsub h.2⟩
  | loop _ _ _ body _ ih =>
    intro labels₁ labels₂ hsub h
    exact ih labels₁ labels₂ hsub h
  | exit l _ =>
    intro labels₁ labels₂ hsub h
    exact hsub l h
  | nil => intros; trivial
  | cons s ss ih_s ih_ss =>
    rename_i labels₁ labels₂ hsub h
    exact ⟨ih_s labels₁ labels₂ hsub h.1, ih_ss labels₁ labels₂ hsub h.2⟩

/-- If every statement in a list is a `.cmd`, then `exitsCoveredByBlocks` holds
    for any labels (since `.cmd` has no exit statements). -/
theorem all_cmd_exitsCoveredByBlocks
    {P : PureExpr} {CmdT : Type}
    (labels : List String) (ss : List (Stmt P CmdT))
    (h : ∀ s ∈ ss, ∃ c, s = Stmt.cmd c) :
    Block.exitsCoveredByBlocks labels ss := by
  induction ss with
  | nil => trivial
  | cons hd tl ih =>
    constructor
    · obtain ⟨c, hc⟩ := h hd (.head _)
      subst hc; exact True.intro
    · exact ih (fun s hs => h s (.tail _ hs))

/-- `Block.checkExitsCoveredByBlocks` is sound for `Block.exitsCoveredByBlocks`. -/
theorem Block.exitsCoveredByBlocks_of_check
    {P : PureExpr} {CmdT : Type}
    {labels : List String} {ss : List (Stmt P CmdT)}
    (h : Block.checkExitsCoveredByBlocks labels ss = true) :
    Block.exitsCoveredByBlocks labels ss := by
  suffices hstmt : ∀ (s : Stmt P CmdT) labels,
      Stmt.checkExitsCoveredByBlocks labels s = true →
        Stmt.exitsCoveredByBlocks labels s by
    induction ss with
    | nil => trivial
    | cons s ss ih =>
      simp only [Block.checkExitsCoveredByBlocks, Bool.and_eq_true] at h
      exact ⟨hstmt s labels h.1, ih h.2⟩
  intro s
  induction s using Stmt.rec (motive_2 := fun ss => ∀ labels,
      Block.checkExitsCoveredByBlocks labels ss = true →
        Block.exitsCoveredByBlocks labels ss) with
  | cmd _ => intros; trivial
  | block l ss _ ih =>
    intro labels h
    exact ih (l :: labels) h
  | ite _ tss ess _ ih_t ih_e =>
    intro labels h
    simp only [Stmt.checkExitsCoveredByBlocks, Bool.and_eq_true] at h
    exact ⟨ih_t labels h.1, ih_e labels h.2⟩
  | loop _ _ _ body _ ih =>
    intro labels h
    exact ih labels h
  | exit l _ =>
    intro labels h
    simp only [Stmt.checkExitsCoveredByBlocks, decide_eq_true_eq] at h
    exact h
  | nil => intros; trivial
  | cons s ss ih_s ih_ss =>
    rename_i labels h
    simp only [Block.checkExitsCoveredByBlocks, Bool.and_eq_true] at h
    exact ⟨ih_s labels h.1, ih_ss labels h.2⟩

theorem Block.getBlockLabels_block_cons {P : PureExpr} {C : Type}
    (l : String) (bss : List (Stmt P C)) (md : MetaData P)
    (rest : List (Stmt P C)) :
    Block.getBlockLabels (.block l bss md :: rest) =
      (l :: Block.getBlockLabels bss) ++ Block.getBlockLabels rest := by
  show Block.getBlockLabels.stmtGetBlockLabels _ ++ _ = _
  rfl

theorem Block.getBlockLabels_ite_cons {P : PureExpr} {C : Type}
    (c : Imperative.ExprOrNondet P) (tss ess : List (Stmt P C))
    (md : MetaData P) (rest : List (Stmt P C)) :
    Block.getBlockLabels (.ite c tss ess md :: rest) =
      (Block.getBlockLabels tss ++ Block.getBlockLabels ess)
        ++ Block.getBlockLabels rest := by
  show Block.getBlockLabels.stmtGetBlockLabels _ ++ _ = _
  rfl

theorem Block.getBlockLabels_loop_cons {P : PureExpr} {C : Type}
    (c : Imperative.ExprOrNondet P) (m : Option P.Expr)
    (is : List (String × P.Expr)) (bss : List (Stmt P C))
    (md : MetaData P) (rest : List (Stmt P C)) :
    Block.getBlockLabels (.loop c m is bss md :: rest) =
      Block.getBlockLabels bss ++ Block.getBlockLabels rest := by
  show Block.getBlockLabels.stmtGetBlockLabels _ ++ _ = _
  rfl

theorem Block.getBlockLabels_cmd_cons {P : PureExpr} {C : Type}
    (c : C) (rest : List (Stmt P C)) :
    Block.getBlockLabels (.cmd c :: rest) = Block.getBlockLabels rest := by
  show Block.getBlockLabels.stmtGetBlockLabels _ ++ _ = _
  rfl

theorem Block.getBlockLabels_exit_cons {P : PureExpr} {C : Type}
    (l : String) (md : MetaData P) (rest : List (Stmt P C)) :
    Block.getBlockLabels (.exit l md :: rest) =
      Block.getBlockLabels rest := by
  show Block.getBlockLabels.stmtGetBlockLabels _ ++ _ = _
  rfl

@[expose] def Block.userLabelsShapeNodup {P : PureExpr} {C : Type}
    (ss : List (Stmt P C)) : Prop :=
  (∀ l ∈ Block.getBlockLabels ss, ¬ String.HasUnderscoreDigitSuffix l) ∧
  (Block.getBlockLabels ss).Nodup

/-! # `getBlockLabels` is preserved by `nondetElim`

The structured-to-structured pass `Block.nondetElim` (eliminates
nondeterministic control) preserves the multiset *and order* of user-provided
`.block` labels: every label is carried through verbatim, and the only freshly
generated statements are `.cmd`s (which `getBlockLabels` ignores). Hence the
source-side well-formedness condition `userLabelsShapeNodup ss` (a function of
`getBlockLabels ss`) survives the pass. -/

/-! ## Distributivity helpers for `getBlockLabels`

`getBlockLabels` is a list-valued structural walk, so the per-constructor
`_out`/havoc-prefix lemmas of the pass (which split via `++` and
`List.map Stmt.cmd`) need these two distributivity facts. -/

/-- `getBlockLabels` of the empty block is empty. -/
theorem Block.getBlockLabels_nil {P : PureExpr} {C : Type} :
    Block.getBlockLabels ([] : List (Stmt P C)) = [] := rfl

/-- `getBlockLabels` distributes over list concatenation. -/
theorem Block.getBlockLabels_append {P : PureExpr} {C : Type}
    (ss₁ ss₂ : List (Stmt P C)) :
    Block.getBlockLabels (ss₁ ++ ss₂) =
      Block.getBlockLabels ss₁ ++ Block.getBlockLabels ss₂ := by
  induction ss₁ with
  | nil => simp [Block.getBlockLabels]
  | cons s rest ih =>
      simp only [List.cons_append, Block.getBlockLabels, ih, List.append_assoc]

/-- A list of `.cmd` statements contributes no user block labels. -/
theorem Block.getBlockLabels_map_cmd {P : PureExpr} {C : Type}
    (cs : List C) :
    Block.getBlockLabels (cs.map (@Stmt.cmd P C)) = ([] : List String) := by
  induction cs with
  | nil => simp [Block.getBlockLabels]
  | cons c rest ih =>
      simp only [List.map_cons]
      rw [Block.getBlockLabels_cmd_cons, ih]

/-! ### Distribution of Block-level shape predicates over `++`

These syntactic lemmas distribute the structural walkers (`initVars`,
`noNondetGuards`, `loopHasNoInvariants`, `modifiedVars`, `noInitsAnywhere`,
`loopBodyNoInits`) over list concatenation. They are consumed by the
transform correctness proofs, which all import this base module. -/

/-- `Block.initTypes` distributes over list append. -/
theorem Block.initTypes_append [HasInitTypesImp P C] (as bs : Block P C) :
    Block.initTypes (as ++ bs) = Block.initTypes as ++ Block.initTypes bs := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append, Block.initTypes, ih, List.append_assoc]

/-- `Block.measures` distributes over list append. -/
theorem Block.measures_append (as bs : Block P C) :
    Block.measures (as ++ bs) = Block.measures as ++ Block.measures bs := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append, Block.measures, ih, List.append_assoc]

/-- Concatenation distributes over `Block.initVars`. -/
theorem Block.initVars_append [HasFvars P] (xs ys : List (Stmt P (Cmd P))) :
    Block.initVars (xs ++ ys) = Block.initVars xs ++ Block.initVars ys := by
  induction xs with
  | nil => simp [Block.initVars]
  | cons x rest ih =>
    simp [ih, List.append_assoc]

/-- `Block.noNondetGuards` distributes over `++`, at any command type `C`: a
concatenation has no nondeterministic guard exactly when both parts do. -/
theorem Block.noNondetGuards_append (xs ys : List (Stmt P C)) :
    Block.noNondetGuards (xs ++ ys) =
      (Block.noNondetGuards xs && Block.noNondetGuards ys) := by
  induction xs with
  | nil => simp [Block.noNondetGuards]
  | cons x rest ih => simp [Block.noNondetGuards, ih, Bool.and_assoc]

/-- `Block.allSubstmts` distributes over `++`, at any command type `C`: a
predicate holds of every substatement of a concatenation exactly when it holds
of every substatement of each part. -/
theorem Block.allSubstmts_append (f : Stmt P C → Bool) (xs ys : List (Stmt P C)) :
    Block.allSubstmts f (xs ++ ys) =
      (Block.allSubstmts f xs && Block.allSubstmts f ys) := by
  induction xs with
  | nil => simp [Block.allSubstmts]
  | cons x rest ih => simp [Block.allSubstmts, ih, Bool.and_assoc]

/-- `Block.loopHasNoInvariants` distributes over `++`. -/
theorem Block.loopHasNoInvariants_append (xs ys : List (Stmt P (Cmd P))) :
    Block.loopHasNoInvariants (xs ++ ys) =
      (Block.loopHasNoInvariants xs && Block.loopHasNoInvariants ys) := by
  induction xs with
  | nil => simp [Block.loopHasNoInvariants]
  | cons x rest ih => simp [Block.loopHasNoInvariants, ih, Bool.and_assoc]

/-- `Block.modifiedVars` distributes over list append. -/
theorem Block.modifiedVars_append [HasVarsImp P C] (xs ys : List (Stmt P C)) :
    Block.modifiedVars (xs ++ ys) = Block.modifiedVars xs ++ Block.modifiedVars ys := by
  induction xs with
  | nil => simp [Block.modifiedVars]
  | cons x rest ih =>
      simp only [List.cons_append, Block.modifiedVars, ih, List.append_assoc]

/-- Concatenation distributes over `Block.noInitsAnywhere`. -/
theorem Block.noInitsAnywhere_append (xs ys : List (Stmt P (Cmd P))) :
    Block.noInitsAnywhere (xs ++ ys) =
      (Block.noInitsAnywhere xs && Block.noInitsAnywhere ys) := by
  induction xs with
  | nil => simp [Block.noInitsAnywhere]
  | cons x rest ih =>
    simp [Block.noInitsAnywhere, ih, Bool.and_assoc]

/-! ## `initVars` / `noInitsAnywhere` correspondence

These mutually recursive lemmas connect the deep `initVars` traversal with
`noInitsAnywhere`: a tree has no inits anywhere exactly when its deep `initVars`
list is empty. -/

mutual
/-- No inits anywhere ⇒ the deep `initVars` list is empty (`= []`). -/
theorem Stmt.initVars_eq_nil_of_noInitsAnywhere [HasFvars P]
    (s : Stmt P (Cmd P)) (h : Stmt.noInitsAnywhere s = true) :
    Stmt.initVars s = [] := by
  match s with
  | .cmd c =>
      cases c <;> simp_all [Stmt.noInitsAnywhere, Stmt.initVars, Cmd.definedVars, HasVarsImp.definedVars]
  | .block lbl bss md =>
      rw [Stmt.noInitsAnywhere] at h
      simp only [Stmt.initVars_block]
      exact Block.initVars_eq_nil_of_noInitsAnywhere bss h
  | .ite g tss ess md =>
      rw [Stmt.noInitsAnywhere, Bool.and_eq_true] at h
      simp only [Stmt.initVars_ite]
      rw [Block.initVars_eq_nil_of_noInitsAnywhere tss h.1,
          Block.initVars_eq_nil_of_noInitsAnywhere ess h.2, List.append_nil]
  | .loop g m inv bss md =>
      rw [Stmt.noInitsAnywhere] at h
      simp only [Stmt.initVars_loop]
      exact Block.initVars_eq_nil_of_noInitsAnywhere bss h
  | .exit lbl md => simp [Stmt.initVars]
  termination_by sizeOf s

/-- A statement list with no initialization anywhere in its syntax tree has an
empty deep `initVars` list. -/
theorem Block.initVars_eq_nil_of_noInitsAnywhere [HasFvars P]
    (ss : List (Stmt P (Cmd P))) (h : Block.noInitsAnywhere ss = true) :
    Block.initVars ss = [] := by
  match ss with
  | [] => simp [Block.initVars]
  | s :: rest =>
      rw [Block.noInitsAnywhere, Bool.and_eq_true] at h
      simp only [Block.initVars_cons]
      rw [Stmt.initVars_eq_nil_of_noInitsAnywhere s h.1,
          Block.initVars_eq_nil_of_noInitsAnywhere rest h.2, List.append_nil]
  termination_by sizeOf ss
end

mutual
/-- Empty deep `initVars` list ⇒ no inits anywhere (converse of
`initVars_eq_nil_of_noInitsAnywhere`). -/
theorem Stmt.noInitsAnywhere_of_initVars_nil [HasFvars P]
    (s : Stmt P (Cmd P)) (h : Stmt.initVars s = []) :
    Stmt.noInitsAnywhere s = true := by
  match s with
  | .cmd c => cases c <;> simp_all [Stmt.noInitsAnywhere, Stmt.initVars, Cmd.definedVars, HasVarsImp.definedVars]
  | .block lbl bss md =>
      rw [Stmt.initVars_block] at h; simp only [Stmt.noInitsAnywhere]
      exact Block.noInitsAnywhere_of_initVars_nil bss h
  | .ite g tss ess md =>
      rw [Stmt.initVars_ite, List.append_eq_nil_iff] at h
      simp only [Stmt.noInitsAnywhere,
        Block.noInitsAnywhere_of_initVars_nil tss h.1,
        Block.noInitsAnywhere_of_initVars_nil ess h.2, Bool.and_true]
  | .loop g m inv bss md =>
      rw [Stmt.initVars_loop] at h; simp only [Stmt.noInitsAnywhere]
      exact Block.noInitsAnywhere_of_initVars_nil bss h
  | .exit lbl md => simp [Stmt.noInitsAnywhere]
  termination_by sizeOf s

/-- An empty deep `initVars` list implies that the statement list contains no
initialization anywhere in its syntax tree. -/
theorem Block.noInitsAnywhere_of_initVars_nil [HasFvars P]
    (ss : List (Stmt P (Cmd P))) (h : Block.initVars ss = []) :
    Block.noInitsAnywhere ss = true := by
  match ss with
  | [] => simp [Block.noInitsAnywhere]
  | s :: rest =>
      rw [Block.initVars_cons, List.append_eq_nil_iff] at h
      simp only [Block.noInitsAnywhere,
        Stmt.noInitsAnywhere_of_initVars_nil s h.1,
        Block.noInitsAnywhere_of_initVars_nil rest h.2, Bool.and_true]
  termination_by sizeOf ss
end

/-- On any block, `(Block.initVars ss).isEmpty = Block.noInitsAnywhere ss`:
both walk the same tree and `.init` is the sole producer of an `initVars`
entry. -/
theorem Block.isEmpty_initVars_eq_noInitsAnywhere [HasFvars P]
    (ss : List (Stmt P (Cmd P))) :
    (Block.initVars ss).isEmpty = Block.noInitsAnywhere ss := by
  rcases he : (Block.initVars ss).isEmpty with _ | _
  · symm
    rw [Bool.eq_false_iff, Ne]
    intro hn
    rw [Block.initVars_eq_nil_of_noInitsAnywhere ss hn] at he
    simp at he
  · symm
    rw [List.isEmpty_iff] at he
    exact Block.noInitsAnywhere_of_initVars_nil ss he

/-- Concatenation distributes over `Block.loopBodyNoInits`. -/
theorem Block.loopBodyNoInits_append [HasFvars P] (xs ys : List (Stmt P (Cmd P))) :
    Block.loopBodyNoInits (xs ++ ys) =
      (Block.loopBodyNoInits xs && Block.loopBodyNoInits ys) := by
  induction xs with
  | nil => simp [Block.loopBodyNoInits]
  | cons x rest ih =>
    simp [Block.loopBodyNoInits, ih, Bool.and_assoc]

/-- Concatenation distributes over `Block.noMeasureLoops`. -/
theorem Block.noMeasureLoops_append (xs ys : List (Stmt P (Cmd P))) :
    Block.noMeasureLoops (xs ++ ys) =
      (Block.noMeasureLoops xs && Block.noMeasureLoops ys) := by
  induction xs with
  | nil => simp [Block.noMeasureLoops]
  | cons x rest ih => simp [Block.noMeasureLoops, ih, Bool.and_assoc]

/-- `Block.definedVars` distributes over `++`. -/
theorem Block.definedVars_append [HasVarsImp P C] (xs ys : List (Stmt P C))
    (excludeScoped : Bool) :
    Block.definedVars (xs ++ ys) excludeScoped =
      Block.definedVars xs excludeScoped ++ Block.definedVars ys excludeScoped := by
  induction xs with
  | nil => simp [Block.definedVars]
  | cons x rest ih =>
    simp only [List.cons_append, Block.definedVars, ih, List.append_assoc]

/-- A `havoc` of a register is def-use well-formed exactly when that register is
already defined. -/
theorem havoc_defUseWellFormed {P : PureExpr} [HasFvars P] [HasOps P]
    [DecidableEq P.Ident]
    (defined declared : P.Ident → Bool) (x : P.Ident) (md : MetaData P) :
    Stmt.defUseWellFormed defined declared
      (.cmd (HasHavoc.havoc (P := P) (CmdT := Cmd P) x md)) = defined x := by
  change Stmt.defUseWellFormed defined declared
    (.cmd (Cmd.set (P.ofIdent x) .nondet md)) = defined x
  simp [Stmt.defUseWellFormed, HasVarsImp.readVars, HasVarsImp.modifiedVars,
    HasVarsImp.definedVars, HasOpsImp.getOps, Cmd.getVars, Cmd.modifiedVars,
    Cmd.definedVars, Cmd.getOps, ExprOrNondet.getVars]

/-- A nondeterministic `init` of an as-yet-undefined register is def-use
well-formed. -/
theorem init_defUseWellFormed {P : PureExpr} [HasFvars P] [HasOps P]
    [DecidableEq P.Ident]
    (defined declared : P.Ident → Bool) (x : P.Ident) (ty : P.Ty)
    (md : MetaData P) (hx : defined x = false) :
    Stmt.defUseWellFormed defined declared
      (.cmd (HasInit.init (P := P) (CmdT := Cmd P) x ty .nondet md)) = true := by
  change Stmt.defUseWellFormed defined declared
    (.cmd (Cmd.init x ty .nondet md)) = true
  simp [Stmt.defUseWellFormed, HasVarsImp.readVars, HasVarsImp.modifiedVars,
    HasVarsImp.definedVars, HasOpsImp.getOps, Cmd.getVars, Cmd.modifiedVars,
    Cmd.definedVars, Cmd.getOps, ExprOrNondet.getVars, hx]

/-- `Block.defUseWellFormed` holds of a prefix whenever it holds of the whole
    concatenation.  Only the prefix direction: the suffix was checked against the
    *extended* defined/declared predicates, not the ones given here, so it does not
    follow at the same predicates. -/
theorem Block.defUseWellFormed_of_append_left [HasVarsImp P C] [HasFvars P] [HasOps P]
    [HasOpsImp P C] [DecidableEq P.Ident]
    {definedVars declaredFuncs : P.Ident → Bool} {xs ys : List (Stmt P C)}
    (h : Block.defUseWellFormed definedVars declaredFuncs (xs ++ ys) = true) :
    Block.defUseWellFormed definedVars declaredFuncs xs = true := by
  induction xs generalizing definedVars declaredFuncs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.cons_append, Block.defUseWellFormed, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩

/-- The annotation check of a concatenation checks the second part after the first's
    definitions (`Block.extendTyping`). -/
theorem Block.fvarTypesWellAnnotated_append [HasTypedVarsImp P C] [HasFvars P]
    (Γ : VarTyping P) (a b : List (Stmt P C)) :
    Block.fvarTypesWellAnnotated Γ (a ++ b) ↔
      Block.fvarTypesWellAnnotated Γ a ∧
        Block.fvarTypesWellAnnotated (Block.extendTyping Γ a) b := by
  induction a generalizing Γ with
  | nil => simp [Block.fvarTypesWellAnnotated, Block.extendTyping]
  | cons s a ih =>
    simp only [List.cons_append, Block.fvarTypesWellAnnotated, Block.extendTyping, ih, and_assoc]

/-- `Block.fvarTypesWellAnnotated` holds of a prefix whenever it holds of the whole
    concatenation. -/
theorem Block.fvarTypesWellAnnotated_of_append_left [HasTypedVarsImp P C] [HasFvars P]
    {Γ : VarTyping P} {xs ys : List (Stmt P C)}
    (h : Block.fvarTypesWellAnnotated Γ (xs ++ ys)) :
    Block.fvarTypesWellAnnotated Γ xs := by
  induction xs generalizing Γ with
  | nil => trivial
  | cons x rest ih =>
    simp only [List.cons_append, Block.fvarTypesWellAnnotated] at h ⊢
    exact ⟨h.1, ih h.2⟩

/-- A typing that types every variable `Γ` types, at the same type, annotates every list
    of occurrences `Γ` annotates. -/
theorem VarTyping.annotates_mono {Γ Γ' : VarTyping P}
    (hle : ∀ x ty, Γ x = some ty → Γ' x = some ty) {occs : List (P.Ident × P.Ty)}
    (h : Γ.annotates occs) : Γ'.annotates occs :=
  fun x ty hm => hle x ty (h x ty hm)

/-- Extending two typings with the same definitions keeps one typing every variable the
    other types. -/
theorem VarTyping.extend_mono {Γ Γ' : VarTyping P}
    (hle : ∀ x ty, Γ x = some ty → Γ' x = some ty) (d : List (P.Ident × P.Ty)) :
    ∀ x ty, Γ.extend d x = some ty → Γ'.extend d x = some ty := by
  intro x ty h
  simp only [VarTyping.extend] at h ⊢
  cases hf : d.find? (fun e => e.1 == x) with
  | some e => rw [hf] at h; exact h
  | none => rw [hf] at h; exact hle x ty h

/-- Typings that agree on the variables of the occurrences `occs` agree on annotating
    `occs`. -/
theorem VarTyping.annotates_congr {Γ Γ' : VarTyping P} {occs : List (P.Ident × P.Ty)}
    (h : Γ.annotates occs) (hag : ∀ x ty, (x, ty) ∈ occs → Γ' x = Γ x) :
    Γ'.annotates occs :=
  fun x ty hm => (hag x ty hm).trans (h x ty hm)

/-- Extending typings that agree at `y` with the same definitions keeps them agreeing
    at `y`. -/
theorem VarTyping.extend_congr {Γ Γ' : VarTyping P} (d : List (P.Ident × P.Ty)) {y : P.Ident}
    (h : Γ' y = Γ y) : Γ'.extend d y = Γ.extend d y := by
  simp only [VarTyping.extend]
  split
  · rfl
  · exact h

/-- Extending a typing leaves the variables the definitions do not name unchanged. -/
theorem VarTyping.extend_of_not_mem {Γ : VarTyping P} {d : List (P.Ident × P.Ty)} {x : P.Ident}
    (hx : x ∉ d.map Prod.fst) : Γ.extend d x = Γ x := by
  cases hf : d.find? (fun e => e.1 == x) with
  | some e =>
    have he : e.1 = x := by simpa using List.find?_some hf
    exact absurd (List.mem_map.2 ⟨e, List.mem_of_find?_eq_some hf, he⟩) hx
  | none => simp only [VarTyping.extend, hf]

mutual
/-- The annotation check is monotone in the typing. -/
theorem Stmt.fvarTypesWellAnnotated_mono [HasTypedVarsImp P C] [HasFvars P] :
    ∀ (s : Stmt P C) (Γ Γ' : VarTyping P), (∀ x ty, Γ x = some ty → Γ' x = some ty) →
      Stmt.fvarTypesWellAnnotated Γ s → Stmt.fvarTypesWellAnnotated Γ' s
  | .cmd _, _, _, hle, h => VarTyping.annotates_mono hle h
  | .block _ bss _, _, _, hle, h => Block.fvarTypesWellAnnotated_mono bss _ _ hle h
  | .ite _ tss ess _, _, _, hle, h =>
    ⟨VarTyping.annotates_mono hle h.1, Block.fvarTypesWellAnnotated_mono tss _ _ hle h.2.1,
      Block.fvarTypesWellAnnotated_mono ess _ _ hle h.2.2⟩
  | .loop _ _ _ body _, _, _, hle, h =>
    ⟨VarTyping.annotates_mono hle h.1, VarTyping.annotates_mono hle h.2.1,
      VarTyping.annotates_mono hle h.2.2.1,
      Block.fvarTypesWellAnnotated_mono body _ _ hle h.2.2.2⟩
  | .exit _ _, _, _, _, _ => trivial

/-- The annotation check of a statement list is monotone in the typing. -/
theorem Block.fvarTypesWellAnnotated_mono [HasTypedVarsImp P C] [HasFvars P] :
    ∀ (ss : List (Stmt P C)) (Γ Γ' : VarTyping P), (∀ x ty, Γ x = some ty → Γ' x = some ty) →
      Block.fvarTypesWellAnnotated Γ ss → Block.fvarTypesWellAnnotated Γ' ss
  | [], _, _, _, _ => trivial
  | s :: rest, _, _, hle, h =>
    ⟨Stmt.fvarTypesWellAnnotated_mono s _ _ hle h.1,
      Block.fvarTypesWellAnnotated_mono rest _ _ (VarTyping.extend_mono hle _) h.2⟩
end

/-- `VarTyping.annotatesB` decides `VarTyping.annotates`. -/
private theorem VarTyping.annotatesB_iff [DecidableEq P.Ty] {Γ : VarTyping P}
    {occs : List (P.Ident × P.Ty)} : Γ.annotatesB occs = true ↔ Γ.annotates occs := by
  simp only [VarTyping.annotatesB, List.all_eq_true, decide_eq_true_eq, VarTyping.annotates]
  exact ⟨fun h x ty hm => h (x, ty) hm, fun h o hm => h o.1 o.2 hm⟩

mutual
/-- `Stmt.fvarTypesWellAnnotatedB` decides `Stmt.fvarTypesWellAnnotated`. -/
theorem Stmt.fvarTypesWellAnnotatedB_iff [HasTypedVarsImp P C] [HasFvars P] [DecidableEq P.Ty] :
    ∀ (Γ : VarTyping P) (s : Stmt P C),
      Stmt.fvarTypesWellAnnotatedB Γ s = true ↔ Stmt.fvarTypesWellAnnotated Γ s
  | _, .cmd _ => by simp only [Stmt.fvarTypesWellAnnotatedB, Stmt.fvarTypesWellAnnotated,
      VarTyping.annotatesB_iff]
  | _, .block _ bss _ => by
    simp only [Stmt.fvarTypesWellAnnotatedB, Stmt.fvarTypesWellAnnotated]
    exact Block.fvarTypesWellAnnotatedB_iff _ bss
  | _, .ite _ tss ess _ => by
    simp only [Stmt.fvarTypesWellAnnotatedB, Stmt.fvarTypesWellAnnotated, Bool.and_eq_true,
      VarTyping.annotatesB_iff, Block.fvarTypesWellAnnotatedB_iff _ tss,
      Block.fvarTypesWellAnnotatedB_iff _ ess, and_assoc]
  | _, .loop _ _ _ body _ => by
    simp only [Stmt.fvarTypesWellAnnotatedB, Stmt.fvarTypesWellAnnotated, Bool.and_eq_true,
      VarTyping.annotatesB_iff, Block.fvarTypesWellAnnotatedB_iff _ body, and_assoc]
  | _, .exit _ _ => by simp [Stmt.fvarTypesWellAnnotatedB, Stmt.fvarTypesWellAnnotated]

/-- `Block.fvarTypesWellAnnotatedB` decides `Block.fvarTypesWellAnnotated`. -/
theorem Block.fvarTypesWellAnnotatedB_iff [HasTypedVarsImp P C] [HasFvars P] [DecidableEq P.Ty] :
    ∀ (Γ : VarTyping P) (ss : List (Stmt P C)),
      Block.fvarTypesWellAnnotatedB Γ ss = true ↔ Block.fvarTypesWellAnnotated Γ ss
  | _, [] => by simp [Block.fvarTypesWellAnnotatedB, Block.fvarTypesWellAnnotated]
  | Γ, s :: rest => by
    simp only [Block.fvarTypesWellAnnotatedB, Block.fvarTypesWellAnnotated, Bool.and_eq_true,
      Stmt.fvarTypesWellAnnotatedB_iff Γ s, Block.fvarTypesWellAnnotatedB_iff _ rest]
end

/-- Extending a typing twice is extending it once, the later definitions first. -/
private theorem VarTyping.extend_extend (Γ : VarTyping P) (D D₂ : List (P.Ident × P.Ty)) :
    (Γ.extend D).extend D₂ = Γ.extend (D₂ ++ D) := by
  funext y
  simp only [VarTyping.extend, List.find?_append]
  cases List.find? (fun d => d.1 == y) D₂ <;> rfl

/-- The occurrences of variables the definitions `D` do not define are typed by `Γ` as
    annotated, when they are annotated as `Γ` extended with `D` types them. -/
private theorem entryTypedVarsOf_typed {Γ : VarTyping P} {D occs : List (P.Ident × P.Ty)}
    (h : (Γ.extend D).annotates occs) : ∀ o ∈ entryTypedVarsOf D occs, Γ o.1 = some o.2 := by
  intro ⟨x, ty⟩ ho
  simp only [entryTypedVarsOf, List.mem_filter, Option.isNone_iff_eq_none] at ho
  have hx := h x ty ho.1
  simp only [VarTyping.extend, ho.2] at hx
  exact hx

mutual
/-- A well-annotated statement's entry occurrences are typed as annotated. -/
private theorem Stmt.entryTypedVars_typed [HasTypedVarsImp P C] [HasFvars P] {Γ : VarTyping P} :
    ∀ (D : List (P.Ident × P.Ty)) (s : Stmt P C),
      Stmt.fvarTypesWellAnnotated (Γ.extend D) s →
      ∀ o ∈ Stmt.entryTypedVars D s, Γ o.1 = some o.2
  | _, .cmd _, h => entryTypedVarsOf_typed h
  | D, .block _ bss _, h => Block.entryTypedVars_typed D bss h
  | D, .ite _ tss ess _, h => by
    intro o ho
    simp only [Stmt.entryTypedVars, List.mem_append] at ho
    rcases ho with (ho | ho) | ho
    · exact entryTypedVarsOf_typed h.1 o ho
    · exact Block.entryTypedVars_typed D tss h.2.1 o ho
    · exact Block.entryTypedVars_typed D ess h.2.2 o ho
  | D, .loop _ _ _ body _, h => by
    intro o ho
    simp only [Stmt.entryTypedVars, List.mem_append] at ho
    rcases ho with ((ho | ho) | ho) | ho
    · exact entryTypedVarsOf_typed h.1 o ho
    · exact entryTypedVarsOf_typed h.2.1 o ho
    · exact entryTypedVarsOf_typed h.2.2.1 o ho
    · exact Block.entryTypedVars_typed D body h.2.2.2 o ho
  | _, .exit _ _, _ => by simp [Stmt.entryTypedVars]

/-- A well-annotated list's entry occurrences are typed as annotated. -/
private theorem Block.entryTypedVars_typed [HasTypedVarsImp P C] [HasFvars P] {Γ : VarTyping P} :
    ∀ (D : List (P.Ident × P.Ty)) (ss : List (Stmt P C)),
      Block.fvarTypesWellAnnotated (Γ.extend D) ss →
      ∀ o ∈ Block.entryTypedVars D ss, Γ o.1 = some o.2
  | _, [], _ => by simp [Block.entryTypedVars]
  | D, s :: rest, h => by
    intro o ho
    simp only [Block.entryTypedVars, List.mem_append] at ho
    obtain ⟨h1, h2⟩ := h
    rw [VarTyping.extend_extend] at h2
    rcases ho with ho | ho
    · exact Stmt.entryTypedVars_typed D s h1 o ho
    · exact Block.entryTypedVars_typed _ rest h2 o ho
end

/-- Every variable a list's annotations type is typed so by a typing the list is well
    annotated for. -/
private theorem Block.entryTyping_le [HasTypedVarsImp P C] [HasFvars P] {Γ : VarTyping P}
    {ss : List (Stmt P C)} (h : Block.fvarTypesWellAnnotated Γ ss) :
    ∀ x ty, Block.entryTyping ss x = some ty → Γ x = some ty := by
  intro x ty hx
  simp only [Block.entryTyping, VarTyping.ofList, VarTyping.extend] at hx
  split at hx
  · rename_i o ho
    cases hx
    have hox : o.1 = x := by simpa using List.find?_some ho
    rw [← hox]
    exact Block.entryTypedVars_typed (Γ := Γ) [] ss h o (List.mem_of_find?_eq_some ho)
  · cases hx

/-- **Agreeing annotations transport well-annotatedness.** If `ss` is well annotated for
    `Γ` and `ss'`'s annotations agree with `ss`'s (`Block.annotsAgreeB`), then `ss'` is well
    annotated for `Γ`. -/
theorem Block.annotsAgreeB_transport [HasTypedVarsImp P C] [HasFvars P] [DecidableEq P.Ty]
    {Γ : VarTyping P} {ss ss' : List (Stmt P C)} (h : Block.fvarTypesWellAnnotated Γ ss)
    (hA : Block.annotsAgreeB ss ss' = true) : Block.fvarTypesWellAnnotated Γ ss' := by
  simp only [Block.annotsAgreeB, Block.annotsAgreeWithB, Bool.and_eq_true] at hA
  exact Block.fvarTypesWellAnnotated_mono ss' _ _ (Block.entryTyping_le h)
    ((Block.fvarTypesWellAnnotatedB_iff _ ss').mp hA.2)

/-- Def-use well-formedness of a concatenated block splits into well-formedness
of the prefix and of the suffix, the latter checked with the prefix's defined
variables added to the defined set. -/
theorem Block.defUseWellFormed_append [HasVarsImp P C] [HasFvars P] [HasOps P]
    [HasOpsImp P C] [DecidableEq P.Ident]
    (defined declared : P.Ident → Bool) (xs ys : List (Stmt P C)) :
    Block.defUseWellFormed defined declared (xs ++ ys) =
      (Block.defUseWellFormed defined declared xs &&
       Block.defUseWellFormed
        (fun x => defined x || decide (x ∈ Block.definedVars xs true))
        declared ys) := by
  induction xs generalizing defined with
  | nil => simp [Block.defUseWellFormed, Block.definedVars]
  | cons s rest ih =>
    simp only [List.cons_append, Block.defUseWellFormed, ih, Block.definedVars]
    rw [Bool.and_assoc]
    have hp :
        (fun x => defined x || decide (x ∈ Stmt.definedVars s true) ||
          decide (x ∈ Block.definedVars rest true)) =
        (fun x => defined x ||
          decide (x ∈ Stmt.definedVars s true ++ Block.definedVars rest true)) := by
      funext x
      by_cases hs : x ∈ Stmt.definedVars s true <;>
        by_cases hr : x ∈ Block.definedVars rest true <;>
        simp [hs, hr]
    rw [hp]
    simp

/-- Inserting a list of names into a hash set adds exactly those names. -/
private theorem contains_foldl_insert {α : Type} [BEq α] [LawfulBEq α] [Hashable α] :
    ∀ (xs : List α) (acc : Std.HashSet α) (n : α),
      (xs.foldl (·.insert ·) acc).contains n = (acc.contains n || decide (n ∈ xs))
  | [], acc, n => by simp
  | x :: xs, acc, n => by
    rw [List.foldl_cons, contains_foldl_insert xs, Std.HashSet.contains_insert]
    by_cases h : x = n
    · subst h; simp
    · have h' : n ≠ x := fun e => h e.symm
      simp [beq_eq_false_iff_ne.mpr h, h']

mutual
/-- The hashed check computes `Stmt.defUseWellFormed`, with the hash set's names counted as
    defined. -/
theorem Stmt.defUseWellFormedHashed_eq [HasVarsImp P C] [HasFvars P] [HasOps P]
    [HasOpsImp P C] [DecidableEq P.Ident] [Hashable P.Ident]
    (acc : Std.HashSet P.Ident) (defined declared : P.Ident → Bool) (s : Stmt P C) :
    Stmt.defUseWellFormedHashed acc defined declared s =
      Stmt.defUseWellFormed (fun n => defined n || acc.contains n) declared s := by
  match s with
  | .cmd c => simp only [Stmt.defUseWellFormedHashed, Stmt.defUseWellFormed]
  | .block l bss md =>
    simp only [Stmt.defUseWellFormedHashed, Stmt.defUseWellFormed]
    exact Block.defUseWellFormedHashed_eq acc defined declared bss
  | .ite g tss ess md =>
    simp only [Stmt.defUseWellFormedHashed, Stmt.defUseWellFormed]
    rw [Block.defUseWellFormedHashed_eq acc defined declared tss,
      Block.defUseWellFormedHashed_eq acc defined declared ess]
  | .loop g m inv body md =>
    simp only [Stmt.defUseWellFormedHashed, Stmt.defUseWellFormed]
    rw [Block.defUseWellFormedHashed_eq acc defined declared body]
  | .exit l md => rfl
  termination_by sizeOf s

/-- The hashed check computes `Block.defUseWellFormed`, with the hash set's names counted
    as defined. -/
theorem Block.defUseWellFormedHashed_eq [HasVarsImp P C] [HasFvars P] [HasOps P]
    [HasOpsImp P C] [DecidableEq P.Ident] [Hashable P.Ident]
    (acc : Std.HashSet P.Ident) (defined declared : P.Ident → Bool) (ss : List (Stmt P C)) :
    Block.defUseWellFormedHashed acc defined declared ss =
      Block.defUseWellFormed (fun n => defined n || acc.contains n) declared ss := by
  match ss with
  | [] => rfl
  | s :: rest =>
    simp only [Block.defUseWellFormedHashed, Block.defUseWellFormed]
    rw [Stmt.defUseWellFormedHashed_eq acc defined declared s,
      Block.defUseWellFormedHashed_eq _ defined declared rest]
    have hp : (fun n => defined n ||
          ((Stmt.definedVars s true).foldl (·.insert ·) acc).contains n) =
        (fun n => defined n || acc.contains n || decide (n ∈ Stmt.definedVars s true)) := by
      funext n
      rw [contains_foldl_insert, Bool.or_assoc]
    rw [hp]
  termination_by sizeOf ss
end

/-- Adding definitions to the map extends the overlaid typing with them. -/
private theorem VarTyping.overlay_insertDefs [DecidableEq P.Ident] [Hashable P.Ident]
    (M : Std.HashMap P.Ident P.Ty) (Γ : VarTyping P) :
    ∀ D : List (P.Ident × P.Ty),
      VarTyping.overlay (VarTyping.insertDefs M D) Γ = (VarTyping.overlay M Γ).extend D
  | [] => rfl
  | d :: D => by
    funext x
    have ih := congrFun (VarTyping.overlay_insertDefs M Γ D) x
    simp only [VarTyping.insertDefs, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at ih ⊢
    simp only [VarTyping.overlay, Std.HashMap.getElem?_insert] at ih ⊢
    by_cases h : d.1 = x
    · subst h; simp [VarTyping.extend]
    · have h' : (d.1 == x) = false := beq_eq_false_iff_ne.mpr h
      simp only [h', Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      simp only [VarTyping.extend]
      rw [List.find?_cons_of_neg (by simpa using h)]

/-- The empty map adds nothing to a typing. -/
private theorem VarTyping.overlay_empty [DecidableEq P.Ident] [Hashable P.Ident] (Γ : VarTyping P) :
    VarTyping.overlay (∅ : Std.HashMap P.Ident P.Ty) Γ = Γ := by
  funext x; simp [VarTyping.overlay]

mutual
/-- The hashed annotation check computes `Stmt.fvarTypesWellAnnotatedB` on the overlaid
    typing. -/
theorem Stmt.fvarTypesWellAnnotatedHashed_eq [HasTypedVarsImp P C] [HasFvars P]
    [DecidableEq P.Ty] [DecidableEq P.Ident] [Hashable P.Ident]
    (M : Std.HashMap P.Ident P.Ty) (Γ : VarTyping P) (s : Stmt P C) :
    Stmt.fvarTypesWellAnnotatedHashed M Γ s =
      Stmt.fvarTypesWellAnnotatedB (VarTyping.overlay M Γ) s := by
  match s with
  | .cmd c => rfl
  | .block l bss md =>
    simp only [Stmt.fvarTypesWellAnnotatedHashed, Stmt.fvarTypesWellAnnotatedB]
    exact Block.fvarTypesWellAnnotatedHashed_eq M Γ bss
  | .ite g tss ess md =>
    simp only [Stmt.fvarTypesWellAnnotatedHashed, Stmt.fvarTypesWellAnnotatedB]
    rw [Block.fvarTypesWellAnnotatedHashed_eq M Γ tss,
      Block.fvarTypesWellAnnotatedHashed_eq M Γ ess]
  | .loop g m inv body md =>
    simp only [Stmt.fvarTypesWellAnnotatedHashed, Stmt.fvarTypesWellAnnotatedB]
    rw [Block.fvarTypesWellAnnotatedHashed_eq M Γ body]
  | .exit l md => rfl
  termination_by sizeOf s

/-- The hashed annotation check computes `Block.fvarTypesWellAnnotatedB` on the overlaid
    typing. -/
theorem Block.fvarTypesWellAnnotatedHashed_eq [HasTypedVarsImp P C] [HasFvars P]
    [DecidableEq P.Ty] [DecidableEq P.Ident] [Hashable P.Ident]
    (M : Std.HashMap P.Ident P.Ty) (Γ : VarTyping P) (ss : List (Stmt P C)) :
    Block.fvarTypesWellAnnotatedHashed M Γ ss =
      Block.fvarTypesWellAnnotatedB (VarTyping.overlay M Γ) ss := by
  match ss with
  | [] => rfl
  | s :: rest =>
    simp only [Block.fvarTypesWellAnnotatedHashed, Block.fvarTypesWellAnnotatedB]
    rw [Stmt.fvarTypesWellAnnotatedHashed_eq M Γ s,
      Block.fvarTypesWellAnnotatedHashed_eq _ Γ rest, VarTyping.overlay_insertDefs]
  termination_by sizeOf ss
end

/-- **The hashed annotation check from an empty map is `Block.fvarTypesWellAnnotatedB`.** -/
theorem Block.fvarTypesWellAnnotatedHashed_empty [HasTypedVarsImp P C] [HasFvars P]
    [DecidableEq P.Ty] [DecidableEq P.Ident] [Hashable P.Ident]
    (Γ : VarTyping P) (ss : List (Stmt P C)) :
    Block.fvarTypesWellAnnotatedHashed ∅ Γ ss = Block.fvarTypesWellAnnotatedB Γ ss := by
  rw [Block.fvarTypesWellAnnotatedHashed_eq, VarTyping.overlay_empty]

/-- **The hashed check from an empty set is `Block.defUseWellFormed`.** -/
theorem Block.defUseWellFormedHashed_empty [HasVarsImp P C] [HasFvars P] [HasOps P]
    [HasOpsImp P C] [DecidableEq P.Ident] [Hashable P.Ident]
    (defined declared : P.Ident → Bool) (ss : List (Stmt P C)) :
    Block.defUseWellFormedHashed ∅ defined declared ss =
      Block.defUseWellFormed defined declared ss := by
  rw [Block.defUseWellFormedHashed_eq]
  congr 1
  funext n
  simp

/-- The hashed filter is `entryTypedVarsOf` when the set holds the definitions' names. -/
private theorem entryTypedVarsOfHashed_eq [DecidableEq P.Ident] [Hashable P.Ident]
    {defd : Std.HashSet P.Ident} {D : List (P.Ident × P.Ty)}
    (h : ∀ x, defd.contains x = decide (x ∈ D.map Prod.fst)) (occs : List (P.Ident × P.Ty)) :
    entryTypedVarsOfHashed defd occs = entryTypedVarsOf D occs := by
  simp only [entryTypedVarsOfHashed, entryTypedVarsOf, h]
  refine List.filter_congr fun o _ => ?_
  cases hf : D.find? (fun d => d.1 == o.1) with
  | none =>
    rw [List.find?_eq_none] at hf
    have hx : o.1 ∉ D.map Prod.fst := fun hm => by
      obtain ⟨d, hd, he⟩ := List.mem_map.mp hm
      exact hf d hd (beq_iff_eq.mpr he)
    simp [hx]
  | some d =>
    have hb : (d.1 == o.1) = true := by
      have h1 := List.find?_some hf
      exact h1
    have hx : o.1 ∈ D.map Prod.fst :=
      List.mem_map.mpr ⟨d, List.mem_of_find?_eq_some hf, beq_iff_eq.mp hb⟩
    simp [hx]

mutual
/-- The hashed entry occurrences of a statement are `Stmt.entryTypedVars`, when the set holds
    the names of the definitions in scope. -/
theorem Stmt.entryTypedVarsHashed_eq [HasTypedVarsImp P C] [HasFvars P]
    [DecidableEq P.Ident] [Hashable P.Ident] :
    ∀ {defd : Std.HashSet P.Ident} {D : List (P.Ident × P.Ty)},
      (∀ x, defd.contains x = decide (x ∈ D.map Prod.fst)) →
      ∀ s : Stmt P C, Stmt.entryTypedVarsHashed defd s = Stmt.entryTypedVars D s
  | _, _, h, .cmd _ => entryTypedVarsOfHashed_eq h _
  | _, _, h, .block _ bss _ => Block.entryTypedVarsHashed_eq h bss
  | _, _, h, .ite _ tss ess _ => by
    simp only [Stmt.entryTypedVarsHashed, Stmt.entryTypedVars, entryTypedVarsOfHashed_eq h,
      Block.entryTypedVarsHashed_eq h tss, Block.entryTypedVarsHashed_eq h ess]
  | _, _, h, .loop _ _ _ body _ => by
    simp only [Stmt.entryTypedVarsHashed, Stmt.entryTypedVars, entryTypedVarsOfHashed_eq h,
      Block.entryTypedVarsHashed_eq h body]
  | _, _, _, .exit _ _ => rfl

/-- The hashed entry occurrences of a list are `Block.entryTypedVars`, when the set holds the
    names of the definitions in scope. -/
theorem Block.entryTypedVarsHashed_eq [HasTypedVarsImp P C] [HasFvars P]
    [DecidableEq P.Ident] [Hashable P.Ident] :
    ∀ {defd : Std.HashSet P.Ident} {D : List (P.Ident × P.Ty)},
      (∀ x, defd.contains x = decide (x ∈ D.map Prod.fst)) →
      ∀ ss : List (Stmt P C), Block.entryTypedVarsHashed defd ss = Block.entryTypedVars D ss
  | _, _, _, [] => rfl
  | defd, D, h, s :: rest => by
    simp only [Block.entryTypedVarsHashed, Block.entryTypedVars]
    rw [Stmt.entryTypedVarsHashed_eq h s]
    congr 1
    refine Block.entryTypedVarsHashed_eq (fun x => ?_) rest
    rw [contains_foldl_insert, h, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.map_append, List.mem_append]
    exact or_comm
end

/-- **The hashed entry occurrences from an empty set are `Block.entryTypedVars []`.** -/
theorem Block.entryTypedVarsHashed_empty [HasTypedVarsImp P C] [HasFvars P]
    [DecidableEq P.Ident] [Hashable P.Ident] (ss : List (Stmt P C)) :
    Block.entryTypedVarsHashed ∅ ss = Block.entryTypedVars [] ss :=
  Block.entryTypedVarsHashed_eq (fun x => by simp) ss

/-- The hashed annotation-agreement check computes `Block.annotsAgreeB`. -/
theorem Block.annotsAgreeHashed_eq [HasTypedVarsImp P C] [HasFvars P] [DecidableEq P.Ty]
    [DecidableEq P.Ident] [Hashable P.Ident] (ss ss' : List (Stmt P C)) :
    Block.annotsAgreeHashed ss ss' = Block.annotsAgreeB ss ss' := by
  simp only [Block.annotsAgreeHashed, Block.annotsAgreeB, Block.annotsAgreeWithB]
  rw [Block.entryTypedVarsHashed_empty, Block.fvarTypesWellAnnotatedHashed_empty,
    VarTyping.overlay_insertDefs, VarTyping.overlay_empty]
  rfl

/-- A name a statement list does not define is defined by none of its members, for any
    command type and at either setting of `excludeScoped` — the two sides are read at the
    same setting, so whichever notion of "defines" is meant, it transfers. -/
theorem all_not_mem_definedVars_of_block [HasIdent P] [HasFvars P]
    {C : Type} [HasVarsImp P C]
    {y : P.Ident} {ss : List (Stmt P C)} {excludeScoped : Bool}
    (h : y ∉ Block.definedVars (P := P) (C := C) ss excludeScoped) :
    ∀ s ∈ ss, y ∉ Stmt.definedVars (P := P) (C := C) s excludeScoped := by
  induction ss with
  | nil => intro s hs; exact absurd hs (List.not_mem_nil)
  | cons s rest ih =>
    rw [Block.definedVars] at h
    intro s' hs'
    rcases List.mem_cons.mp hs' with h_eq | h_in
    · exact h_eq ▸ (fun hc => h (List.mem_append.mpr (Or.inl hc)))
    · exact ih (fun hc => h (List.mem_append.mpr (Or.inr hc))) s' h_in

/-! ## `defUseWellFormed` implies flat read/write definedness

`Stmt.defUseWellFormed` is *flow-sensitive*: it walks a statement threading an
accumulating set of defined names, so a name read at one point need only be
defined by then.  `Stmt.touchedVars` / `Stmt.definedVars` are *flat*: they
collect the whole statement's reads, writes and definitions with no regard for
order.

`Stmt.defined_of_mem_touchedVars` below relates the two: every name a statement touches
but never itself defines must already be defined at entry.  That is what lets a flat
well-formedness condition be *lowered* from a statement list to one of its members, since
the condition on the list exempts names the member's *siblings* define and the condition
on the member alone does not.

The `h_flag` hypothesis says commands have no nested scopes, so their `definedVars` is the
same at either setting of `excludeScoped`. -/

section DefUse

variable [HasFvars P] [HasVarsImp P C] [HasOps P] [HasOpsImp P C] [DecidableEq P.Ident]

/-- Shape of the `h_flag` side condition of the lemmas below: a command's
    scope-excluding definitions are among all of its definitions. -/
@[expose] def CmdDefinedVarsFlagIrrelevant (P : PureExpr) (C : Type) [HasVarsImp P C] : Prop :=
  ∀ (c : C) (m : P.Ident),
    m ∈ HasVarsImp.definedVars (P := P) c true → m ∈ HasVarsImp.definedVars (P := P) c false

omit [HasFvars P] [HasOps P] [HasOpsImp P C] [DecidableEq P.Ident] in
/-- A statement's scope-excluding definitions are among all its definitions.
    Non-recursive: every compound statement has `definedVars _ true = []`, so
    only the command case has content, and that case is `h_flag`. -/
theorem Stmt.definedVars_true_subset_false
    (h_flag : CmdDefinedVarsFlagIrrelevant P C) {s : Stmt P C} {n : P.Ident}
    (hn : n ∈ Stmt.definedVars (P := P) (C := C) s true) :
    n ∈ Stmt.definedVars (P := P) (C := C) s false := by
  match s with
  | .cmd c =>
    simp only [Stmt.definedVars] at hn ⊢
    exact h_flag c n hn
  | .block .. | .ite .. | .loop .. | .exit .. =>
    simp [Stmt.definedVars] at hn

omit [HasFvars P] [HasOps P] [HasOpsImp P C] [DecidableEq P.Ident] in
/-- A statement list's top-level definitions (`definedVars _ true`) are among all of
    its definitions (`definedVars _ false`). -/
theorem Block.definedVars_true_subset_false
    (h_flag : CmdDefinedVarsFlagIrrelevant P C) {ss : Block P C} {n : P.Ident}
    (hn : n ∈ Block.definedVars (P := P) (C := C) ss true) :
    n ∈ Block.definedVars (P := P) (C := C) ss false := by
  induction ss with
  | nil => simp [Block.definedVars] at hn
  | cons s rest ih =>
    rw [Block.definedVars] at hn ⊢
    rcases List.mem_append.mp hn with h | h
    · exact List.mem_append.mpr (Or.inl (Stmt.definedVars_true_subset_false h_flag h))
    · exact List.mem_append.mpr (Or.inr (ih h))

mutual

/-- A name a statement reads or writes, but never defines, is defined at entry.
    The `modifiedVars ++ getVars` core of `Stmt.defined_of_mem_touchedVars`. -/
private theorem Stmt.defined_of_mem_modifiedVars_getVars
    (h_flag : CmdDefinedVarsFlagIrrelevant P C)
    {defined declared : P.Ident → Bool} {s : Stmt P C} {n : P.Ident}
    (h : Stmt.defUseWellFormed defined declared s = true)
    (hn : n ∈ Stmt.modifiedVars (P := P) (C := C) s ++ Stmt.getVars (P := P) (C := C) s)
    (hnd : n ∉ Stmt.definedVars (P := P) (C := C) s false) :
    defined n = true := by
  match s with
  | .cmd c =>
    -- Both `readVars` and `modifiedVars` are checked against `defined`.
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true, List.all_eq_true] at h
    simp only [Stmt.modifiedVars, Stmt.getVars] at hn
    rcases List.mem_append.mp hn with hm | hr
    · exact h.1.1.2 _ hm
    · exact h.1.1.1 _ hr
  | .block l bss md =>
    simp only [Stmt.defUseWellFormed] at h
    simp only [Stmt.modifiedVars, Stmt.getVars] at hn
    simp only [Stmt.definedVars, Bool.false_eq_true, ite_false] at hnd
    exact Block.defined_of_mem_modifiedVars_getVars h_flag h hn hnd
  | .ite cond tbss ebss md =>
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true, List.all_eq_true] at h
    simp only [Stmt.modifiedVars, Stmt.getVars] at hn
    simp only [Stmt.definedVars, Bool.false_eq_true, ite_false] at hnd
    have hnd_t : n ∉ Block.definedVars (P := P) (C := C) tbss false :=
      fun hc => hnd (List.mem_append.mpr (Or.inl hc))
    have hnd_e : n ∉ Block.definedVars (P := P) (C := C) ebss false :=
      fun hc => hnd (List.mem_append.mpr (Or.inr hc))
    have ht : ∀ (_ : n ∈ Block.modifiedVars (P := P) (C := C) tbss ++
        Block.getVars (P := P) (C := C) tbss), defined n = true :=
      fun hx => Block.defined_of_mem_modifiedVars_getVars h_flag h.1.2 hx hnd_t
    have he : ∀ (_ : n ∈ Block.modifiedVars (P := P) (C := C) ebss ++
        Block.getVars (P := P) (C := C) ebss), defined n = true :=
      fun hx => Block.defined_of_mem_modifiedVars_getVars h_flag h.2 hx hnd_e
    rcases List.mem_append.mp hn with hmod | hread
    · rcases List.mem_append.mp hmod with hm | hm
      · exact ht (List.mem_append.mpr (Or.inl hm))
      · exact he (List.mem_append.mpr (Or.inl hm))
    · rcases List.mem_append.mp hread with hgt | he_read
      · rcases List.mem_append.mp hgt with hg | ht_read
        · exact h.1.1.1 _ hg
        · exact ht (List.mem_append.mpr (Or.inr ht_read))
      · exact he (List.mem_append.mpr (Or.inr he_read))
  | .loop guard measure invariants bss md =>
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true, List.all_eq_true] at h
    simp only [Stmt.modifiedVars, Stmt.getVars] at hn
    simp only [Stmt.definedVars, Bool.false_eq_true, ite_false] at hnd
    have hb : ∀ (_ : n ∈ Block.modifiedVars (P := P) (C := C) bss ++
        Block.getVars (P := P) (C := C) bss), defined n = true :=
      fun hx => Block.defined_of_mem_modifiedVars_getVars h_flag h.2 hx hnd
    rcases List.mem_append.mp hn with hmod | hread
    · exact hb (List.mem_append.mpr (Or.inl hmod))
    · rcases List.mem_append.mp hread with hpre | hbody
      · rcases List.mem_append.mp hpre with hgm | hinv
        · rcases List.mem_append.mp hgm with hg | hm
          · exact h.1.1.1.1.1.1 _ hg
          · exact h.1.1.1.1.2 _ hm
        · exact h.1.1.2 _ hinv
      · exact hb (List.mem_append.mpr (Or.inr hbody))
  | .exit l md =>
    simp only [Stmt.modifiedVars, Stmt.getVars, List.append_nil, List.not_mem_nil] at hn

/-- A name a statement *list* reads or writes, but never defines, is defined at
    entry.  Block-level counterpart of
    `Stmt.defined_of_mem_modifiedVars_getVars`; the extra work is that a member may
    be exempted by a *sibling*'s definitions, so the walk has to carry the
    definitions accumulated so far. -/
private theorem Block.defined_of_mem_modifiedVars_getVars
    (h_flag : CmdDefinedVarsFlagIrrelevant P C)
    {defined declared : P.Ident → Bool} {ss : Block P C} {n : P.Ident}
    (h : Block.defUseWellFormed defined declared ss = true)
    (hn : n ∈ Block.modifiedVars (P := P) (C := C) ss ++ Block.getVars (P := P) (C := C) ss)
    (hnd : n ∉ Block.definedVars (P := P) (C := C) ss false) :
    defined n = true := by
  match ss with
  | [] => simp only [Block.modifiedVars, Block.getVars, List.append_nil, List.not_mem_nil] at hn
  | s :: rest =>
    simp only [Block.defUseWellFormed, Bool.and_eq_true] at h
    simp only [Block.modifiedVars, Block.getVars] at hn
    rw [Block.definedVars] at hnd
    have hnd_s : n ∉ Stmt.definedVars (P := P) (C := C) s false :=
      fun hc => hnd (List.mem_append.mpr (Or.inl hc))
    have hnd_r : n ∉ Block.definedVars (P := P) (C := C) rest false :=
      fun hc => hnd (List.mem_append.mpr (Or.inr hc))
    -- The tail is checked against `defined` extended by the head's *top-level*
    -- definitions.  `n` is not one of those, so the extension is inert on `n`.
    have h_tail : ∀ (_ : n ∈ Block.modifiedVars (P := P) (C := C) rest ++
        Block.getVars (P := P) (C := C) rest), defined n = true := by
      intro hrest
      have h_ext := Block.defined_of_mem_modifiedVars_getVars h_flag h.2 hrest hnd_r
      have h_dec : decide (n ∈ Stmt.definedVars (P := P) (C := C) s true) = false := by
        simp only [decide_eq_false_iff_not]
        exact fun hc => hnd_s (Stmt.definedVars_true_subset_false h_flag hc)
      simp only [h_dec, Bool.or_false] at h_ext
      exact h_ext
    have h_head : ∀ (_ : n ∈ Stmt.modifiedVars (P := P) (C := C) s ++
        Stmt.getVars (P := P) (C := C) s), defined n = true :=
      fun hx => Stmt.defined_of_mem_modifiedVars_getVars h_flag h.1 hx hnd_s
    rcases List.mem_append.mp hn with hmod | hread
    · rcases List.mem_append.mp hmod with hm | hm
      · exact h_head (List.mem_append.mpr (Or.inl hm))
      · exact h_tail (List.mem_append.mpr (Or.inl hm))
    · rcases List.mem_append.mp hread with hr | hr
      · exact h_head (List.mem_append.mpr (Or.inr hr))
      · exact h_tail (List.mem_append.mpr (Or.inr hr))

end

mutual

/-- **`defUseWellFormed` implies freshness of everything it defines.**  A name a
    statement defines anywhere inside it must be *undefined* at entry: each `init`
    is checked for freshness against the definedness predicate accumulated so far,
    which always includes the entry predicate.

    Applied to a *tail* `ss` of a statement list, whose accumulated predicate is
    `defined ∪ Stmt.definedVars s true` for the preceding head `s`, this yields
    both `defined n = false` and `n ∉ Stmt.definedVars s true` at once — which is
    exactly what re-establishing a block-level gate on `ss` after running `s`
    needs (see `Core.Logic.blockInitEnvWF_cons_tailE`). -/
theorem Stmt.not_defined_of_mem_definedVars
    {defined declared : P.Ident → Bool} {s : Stmt P C} {n : P.Ident}
    (h : Stmt.defUseWellFormed defined declared s = true)
    (hn : n ∈ Stmt.definedVars (P := P) (C := C) s false) :
    defined n = false := by
  match s with
  | .cmd c =>
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq, Bool.not_eq_true] at h
    simp only [Stmt.definedVars] at hn
    exact h.1.2 _ hn
  | .block l bss md =>
    simp only [Stmt.defUseWellFormed] at h
    simp only [Stmt.definedVars, Bool.false_eq_true, ite_false] at hn
    exact Block.not_defined_of_mem_definedVars h hn
  | .ite cond tbss ebss md =>
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true] at h
    simp only [Stmt.definedVars, Bool.false_eq_true, ite_false] at hn
    rcases List.mem_append.mp hn with ht | he
    · exact Block.not_defined_of_mem_definedVars h.1.2 ht
    · exact Block.not_defined_of_mem_definedVars h.2 he
  | .loop guard measure invariants bss md =>
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true] at h
    simp only [Stmt.definedVars, Bool.false_eq_true, ite_false] at hn
    exact Block.not_defined_of_mem_definedVars h.2 hn
  | .exit l md => simp only [Stmt.definedVars, List.not_mem_nil] at hn

/-- A name a statement *list* defines is undefined at entry: `defUseWellFormed`
    requires each `init` to introduce a fresh name.  Block-level counterpart of
    `Stmt.not_defined_of_mem_definedVars`. -/
theorem Block.not_defined_of_mem_definedVars
    {defined declared : P.Ident → Bool} {ss : Block P C} {n : P.Ident}
    (h : Block.defUseWellFormed defined declared ss = true)
    (hn : n ∈ Block.definedVars (P := P) (C := C) ss false) :
    defined n = false := by
  match ss with
  | [] => simp only [Block.definedVars, List.not_mem_nil] at hn
  | s :: rest =>
    simp only [Block.defUseWellFormed, Bool.and_eq_true] at h
    rw [Block.definedVars] at hn
    rcases List.mem_append.mp hn with hs | hr
    · exact Stmt.not_defined_of_mem_definedVars h.1 hs
    · have h_ext := Block.not_defined_of_mem_definedVars h.2 hr
      simpa using (Bool.or_eq_false_iff.mp h_ext).1

end

/-- **`defUseWellFormed` implies `readWritesDefined`.**  Every name a statement
    touches but does not itself define is already defined at entry. -/
theorem Stmt.defined_of_mem_touchedVars
    (h_flag : CmdDefinedVarsFlagIrrelevant P C)
    {defined declared : P.Ident → Bool} {s : Stmt P C} {n : P.Ident}
    (h : Stmt.defUseWellFormed defined declared s = true)
    (hn : n ∈ Stmt.touchedVars (P := P) (C := C) s)
    (hnd : n ∉ Stmt.definedVars (P := P) (C := C) s false) :
    defined n = true := by
  simp only [Stmt.touchedVars, Stmt.modifiedOrDefinedVars] at hn
  rcases List.mem_append.mp hn with hmod | hread
  · rcases List.mem_append.mp hmod with hm | hd
    · exact Stmt.defined_of_mem_modifiedVars_getVars h_flag h
        (List.mem_append.mpr (Or.inl hm)) hnd
    · exact absurd (Stmt.definedVars_true_subset_false h_flag hd) hnd
  · exact Stmt.defined_of_mem_modifiedVars_getVars h_flag h
      (List.mem_append.mpr (Or.inr hread)) hnd

/-- Every name a statement list touches but does not itself define is already
    defined at entry — the block-level consequence of the flow-sensitive
    `defUseWellFormed`. -/
theorem Block.defined_of_mem_touchedVars
    (h_flag : CmdDefinedVarsFlagIrrelevant P C)
    {defined declared : P.Ident → Bool} {ss : Block P C} {n : P.Ident}
    (h : Block.defUseWellFormed defined declared ss = true)
    (hn : n ∈ Block.touchedVars (P := P) (C := C) ss)
    (hnd : n ∉ Block.definedVars (P := P) (C := C) ss false) :
    defined n = true := by
  simp only [Block.touchedVars, Block.modifiedOrDefinedVars] at hn
  rcases List.mem_append.mp hn with hmod | hread
  · rcases List.mem_append.mp hmod with hm | hd
    · exact Block.defined_of_mem_modifiedVars_getVars h_flag h
        (List.mem_append.mpr (Or.inl hm)) hnd
    · exact absurd (Block.definedVars_true_subset_false h_flag hd) hnd
  · exact Block.defined_of_mem_modifiedVars_getVars h_flag h
      (List.mem_append.mpr (Or.inr hread)) hnd

end DefUse

mutual
/-- A statement free of nondeterministic guards contains no nondeterministic loop. -/
theorem Stmt.not_containsNondetLoop_of_noNondetGuards {P : PureExpr}
    (s : Stmt P (Cmd P)) (h : Stmt.noNondetGuards s = true) :
    Stmt.containsNondetLoop s = false := by
  match s with
  | .cmd c => rw [Stmt.containsNondetLoop]
  | .block lbl bss md =>
      rw [Stmt.containsNondetLoop]
      rw [Stmt.noNondetGuards] at h
      exact Block.not_containsNondetLoop_of_noNondetGuards bss h
  | .ite (.det e) tss ess md =>
      rw [Stmt.containsNondetLoop, Bool.or_eq_false_iff]
      rw [Stmt.noNondetGuards, Bool.and_eq_true] at h
      exact ⟨Block.not_containsNondetLoop_of_noNondetGuards tss h.1,
             Block.not_containsNondetLoop_of_noNondetGuards ess h.2⟩
  | .ite .nondet tss ess md => rw [Stmt.noNondetGuards] at h; exact absurd h (by simp)
  | .loop (.det e) m inv body md =>
      rw [Stmt.containsNondetLoop]
      rw [Stmt.noNondetGuards, Bool.and_eq_true] at h
      exact Block.not_containsNondetLoop_of_noNondetGuards body h.2
  | .loop .nondet m inv body md =>
      rw [Stmt.noNondetGuards] at h; exact absurd h (by simp)
  | .exit lbl md => rw [Stmt.containsNondetLoop]
  termination_by sizeOf s

/-- A block free of nondeterministic guards contains no nondeterministic loop. -/
theorem Block.not_containsNondetLoop_of_noNondetGuards {P : PureExpr}
    (ss : List (Stmt P (Cmd P))) (h : Block.noNondetGuards ss = true) :
    Block.containsNondetLoop ss = false := by
  match ss with
  | [] => rw [Block.containsNondetLoop]
  | s :: rest =>
      rw [Block.containsNondetLoop, Bool.or_eq_false_iff]
      rw [Block.noNondetGuards, Bool.and_eq_true] at h
      exact ⟨Stmt.not_containsNondetLoop_of_noNondetGuards s h.1,
             Block.not_containsNondetLoop_of_noNondetGuards rest h.2⟩
  termination_by sizeOf ss
end

/-- Coverage of a singleton statement list reduces to coverage of the statement. -/
theorem coveredBlock_singleton {P : PureExpr} (labels : List String)
    (s : Stmt P (Cmd P)) (h : Stmt.exitsCoveredByBlocks labels s) :
    Block.exitsCoveredByBlocks labels [s] :=
  ⟨h, trivial⟩

theorem Cmds.definedVars_cons
    {P : PureExpr} (c : Cmd P) (cs : List (Cmd P)) :
    Cmds.definedVars (c :: cs) = Cmd.definedVars c ++ Cmds.definedVars cs := by
  rw [Cmds.definedVars.eq_def]

theorem Cmds.modifiedVars_cons
    {P : PureExpr} (c : Cmd P) (cs : List (Cmd P)) :
    Cmds.modifiedVars (c :: cs) = Cmd.modifiedVars c ++ Cmds.modifiedVars cs := by
  rw [Cmds.modifiedVars.eq_def]

/-! ## User-provided block-label disjointness

`userLabelsShapeNodup`/`userLabelsDisjoint` capture the well-formedness
condition on user-provided `.block` labels needed to produce a CFG with unique
block labels: labels are shape-free (no `_<digits>` generator suffix), pairwise
distinct, and disjoint from a generator state's output. -/

/-- A shape-free user label is never in `stringGens` of any WF state. -/
theorem userLabel_not_in_stringGens_of_shape_free
    {σ : StringGenState} (hwf : StringGenState.WF σ)
    {l : String} (h_shape : ¬ String.HasUnderscoreDigitSuffix l) :
    l ∉ StringGenState.stringGens σ :=
  StringGenState.not_mem_stringGens_of_not_hasUnderscoreDigitSuffix hwf h_shape

/-- A predicate stating that user-provided block labels:
1. are shape-free (do not have the `_<digits>` generator suffix), and
2. consequently do not collide with any label in any WF generator state, and
3. are pairwise distinct (no two `Stmt.block` constructors share a label).

This is the precondition needed for `stmtsToBlocks` to produce a CFG with
unique block labels. The shape-free clause is what cleanly distinguishes user
labels from generator output: client code chooses readable labels (e.g.
`"my_block"`) which never collide with `gen`'s `pf_42`-style output. -/
@[expose] def Block.userLabelsDisjoint {P : PureExpr}
    (ss : List (Stmt P (Cmd P))) (gen' : StringGenState) : Prop :=
  (∀ l ∈ Block.getBlockLabels ss, ¬ String.HasUnderscoreDigitSuffix l) ∧
  (Block.getBlockLabels ss).Nodup ∧
  (∀ l ∈ Block.getBlockLabels ss, l ∉ StringGenState.stringGens gen')

/-- `userLabelsShapeNodup` recovers `userLabelsDisjoint` at any WF generator
state: the third (disjointness) conjunct follows from the shape-free conjunct via
`userLabel_not_in_stringGens_of_shape_free`. -/
theorem Block.userLabelsDisjoint_of_shapeNodup {P : PureExpr}
    (ss : List (Stmt P (Cmd P)))
    (h : Block.userLabelsShapeNodup ss) :
    ∀ gen : StringGenState, StringGenState.WF gen →
      Block.userLabelsDisjoint ss gen := by
  intro gen hwf
  refine ⟨h.1, h.2, ?_⟩
  intro l hl
  exact userLabel_not_in_stringGens_of_shape_free hwf (h.1 l hl)

/-- `userLabelsDisjoint` distributes over `cons`: if a longer list is
disjoint, so is the tail. -/
theorem Block.userLabelsDisjoint_tail {P : PureExpr}
    (s : Stmt P (Cmd P)) (rest : List (Stmt P (Cmd P))) (gen' : StringGenState)
    (h : Block.userLabelsDisjoint (s :: rest) gen') :
    Block.userLabelsDisjoint rest gen' := by
  obtain ⟨h_shape, h_nodup, h_disj⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro l hl; apply h_shape; unfold Block.getBlockLabels
    exact List.mem_append.mpr (Or.inr hl)
  · unfold Block.getBlockLabels at h_nodup
    exact (List.nodup_append.mp h_nodup).2.1
  · intro l hl; apply h_disj; unfold Block.getBlockLabels
    exact List.mem_append.mpr (Or.inr hl)

/-- `userLabelsDisjoint` is antitone in the generator state: a smaller
generator state can only have fewer labels, so disjointness is preserved
when restricting to a subset. -/
theorem Block.userLabelsDisjoint_mono {P : PureExpr}
    (ss : List (Stmt P (Cmd P))) (gen gen' : StringGenState)
    (h : Block.userLabelsDisjoint ss gen')
    (h_sub : StringGenState.stringGens gen ⊆ StringGenState.stringGens gen') :
    Block.userLabelsDisjoint ss gen := by
  obtain ⟨h_shape, h_nodup, h_disj⟩ := h
  refine ⟨h_shape, h_nodup, ?_⟩
  intro l hl h_in_gen
  exact h_disj l hl (h_sub h_in_gen)

/-- `userLabelsDisjoint` for the body of a `Stmt.block`: if the outer
`Stmt.block l bss md :: rest` is disjoint, so are `bss`'s user labels. -/
theorem Block.userLabelsDisjoint_block_body {P : PureExpr}
    (l : String) (bss : List (Stmt P (Cmd P))) (md : MetaData P)
    (rest : List (Stmt P (Cmd P))) (gen' : StringGenState)
    (h : Block.userLabelsDisjoint (Stmt.block l bss md :: rest) gen') :
    Block.userLabelsDisjoint bss gen' := by
  obtain ⟨h_shape, h_nodup, h_disj⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    apply h_shape
    unfold Block.getBlockLabels Block.getBlockLabels.stmtGetBlockLabels
    exact List.mem_append.mpr (Or.inl (List.mem_cons.mpr (Or.inr hx)))
  · -- bss's labels appear inside (l :: bss-labels) ++ rest-labels, so Nodup follows
    unfold Block.getBlockLabels Block.getBlockLabels.stmtGetBlockLabels at h_nodup
    have := (List.nodup_append.mp h_nodup).1
    exact (List.nodup_cons.mp this).2
  · intro x hx
    apply h_disj
    unfold Block.getBlockLabels Block.getBlockLabels.stmtGetBlockLabels
    exact List.mem_append.mpr (Or.inl (List.mem_cons.mpr (Or.inr hx)))

/-- `userLabelsDisjoint` for the then/else branches of a `Stmt.ite`. -/
theorem Block.userLabelsDisjoint_ite_then {P : PureExpr}
    (c : Imperative.ExprOrNondet P) (tss ess : List (Stmt P (Cmd P))) (md : MetaData P)
    (rest : List (Stmt P (Cmd P))) (gen' : StringGenState)
    (h : Block.userLabelsDisjoint (Stmt.ite c tss ess md :: rest) gen') :
    Block.userLabelsDisjoint tss gen' := by
  obtain ⟨h_shape, h_nodup, h_disj⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; apply h_shape
    unfold Block.getBlockLabels Block.getBlockLabels.stmtGetBlockLabels
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hx)))
  · unfold Block.getBlockLabels Block.getBlockLabels.stmtGetBlockLabels at h_nodup
    have := (List.nodup_append.mp h_nodup).1
    exact (List.nodup_append.mp this).1
  · intro x hx; apply h_disj
    unfold Block.getBlockLabels Block.getBlockLabels.stmtGetBlockLabels
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hx)))

/-- `userLabelsDisjoint` for the then/else branches of a `Stmt.ite` (else side). -/
theorem Block.userLabelsDisjoint_ite_else {P : PureExpr}
    (c : Imperative.ExprOrNondet P) (tss ess : List (Stmt P (Cmd P))) (md : MetaData P)
    (rest : List (Stmt P (Cmd P))) (gen' : StringGenState)
    (h : Block.userLabelsDisjoint (Stmt.ite c tss ess md :: rest) gen') :
    Block.userLabelsDisjoint ess gen' := by
  obtain ⟨h_shape, h_nodup, h_disj⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; apply h_shape
    unfold Block.getBlockLabels Block.getBlockLabels.stmtGetBlockLabels
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hx)))
  · unfold Block.getBlockLabels Block.getBlockLabels.stmtGetBlockLabels at h_nodup
    have := (List.nodup_append.mp h_nodup).1
    exact (List.nodup_append.mp this).2.1
  · intro x hx; apply h_disj
    unfold Block.getBlockLabels Block.getBlockLabels.stmtGetBlockLabels
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hx)))

/-- `userLabelsDisjoint` for the body of a `Stmt.loop`. -/
theorem Block.userLabelsDisjoint_loop_body {P : PureExpr}
    (c : Imperative.ExprOrNondet P) (m : Option P.Expr) (is : List (String × P.Expr))
    (bss : List (Stmt P (Cmd P))) (md : MetaData P)
    (rest : List (Stmt P (Cmd P))) (gen' : StringGenState)
    (h : Block.userLabelsDisjoint (Stmt.loop c m is bss md :: rest) gen') :
    Block.userLabelsDisjoint bss gen' := by
  obtain ⟨h_shape, h_nodup, h_disj⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; apply h_shape
    unfold Block.getBlockLabels Block.getBlockLabels.stmtGetBlockLabels
    exact List.mem_append.mpr (Or.inl hx)
  · unfold Block.getBlockLabels Block.getBlockLabels.stmtGetBlockLabels at h_nodup
    exact (List.nodup_append.mp h_nodup).1
  · intro x hx; apply h_disj
    unfold Block.getBlockLabels Block.getBlockLabels.stmtGetBlockLabels
    exact List.mem_append.mpr (Or.inl hx)

/-- Cross-disjointness for `ite`: `tss`'s and `ess`'s user labels are
disjoint (lifted from the outer `Nodup`). -/
theorem Block.userLabels_ite_cross_disj {P : PureExpr}
    (c : Imperative.ExprOrNondet P) (tss ess : List (Stmt P (Cmd P))) (md : MetaData P)
    (rest : List (Stmt P (Cmd P))) (gen' : StringGenState)
    (h : Block.userLabelsDisjoint (Stmt.ite c tss ess md :: rest) gen') :
    (∀ x ∈ Block.getBlockLabels tss, x ∉ Block.getBlockLabels ess) ∧
    (∀ x ∈ Block.getBlockLabels tss, x ∉ Block.getBlockLabels rest) ∧
    (∀ x ∈ Block.getBlockLabels ess, x ∉ Block.getBlockLabels rest) := by
  obtain ⟨_, h_nodup, _⟩ := h
  rw [Block.getBlockLabels_ite_cons] at h_nodup
  -- h_nodup : ((tss-lbls ++ ess-lbls) ++ rest-lbls).Nodup
  have h_outer := List.nodup_append.mp h_nodup
  -- left = tss-lbls ++ ess-lbls; right = rest-lbls
  have h_te_nodup := h_outer.1
  have h_te_inner := List.nodup_append.mp h_te_nodup
  refine ⟨?_, ?_, ?_⟩
  · -- tss vs ess
    intro x h_t h_e
    exact h_te_inner.2.2 x h_t x h_e rfl
  · -- tss vs rest: x ∈ tss-lbls ⊆ left, x ∈ rest-lbls = right
    intro x h_t h_r
    exact h_outer.2.2 x (List.mem_append.mpr (Or.inl h_t)) x h_r rfl
  · -- ess vs rest
    intro x h_e h_r
    exact h_outer.2.2 x (List.mem_append.mpr (Or.inr h_e)) x h_r rfl

/-- Cross-disjointness for `loop`: `bss`'s user labels are disjoint from
`rest`'s user labels. -/
theorem Block.userLabels_loop_cross_disj {P : PureExpr}
    (c : Imperative.ExprOrNondet P) (m : Option P.Expr) (is : List (String × P.Expr))
    (bss : List (Stmt P (Cmd P))) (md : MetaData P)
    (rest : List (Stmt P (Cmd P))) (gen' : StringGenState)
    (h : Block.userLabelsDisjoint (Stmt.loop c m is bss md :: rest) gen') :
    ∀ x ∈ Block.getBlockLabels bss, x ∉ Block.getBlockLabels rest := by
  obtain ⟨_, h_nodup, _⟩ := h
  rw [Block.getBlockLabels_loop_cons] at h_nodup
  have h_outer := List.nodup_append.mp h_nodup
  intro x h_b h_r
  exact h_outer.2.2 x h_b x h_r rfl

/-- The label `l` of a `Stmt.block l bss md` is in the user-label list, so we
can lift the shape-free, Nodup, and disjointness facts to it. -/
theorem Block.userLabel_of_block_head {P : PureExpr}
    (l : String) (bss : List (Stmt P (Cmd P))) (md : MetaData P)
    (rest : List (Stmt P (Cmd P))) (gen' : StringGenState)
    (h : Block.userLabelsDisjoint (Stmt.block l bss md :: rest) gen') :
    ¬ String.HasUnderscoreDigitSuffix l ∧
    l ∉ StringGenState.stringGens gen' ∧
    l ∉ Block.getBlockLabels bss ∧
    l ∉ Block.getBlockLabels rest := by
  obtain ⟨h_shape, h_nodup, h_disj⟩ := h
  have h_l_in : l ∈ Block.getBlockLabels (Stmt.block l bss md :: rest) := by
    unfold Block.getBlockLabels Block.getBlockLabels.stmtGetBlockLabels
    exact List.mem_append.mpr (Or.inl (List.mem_cons.mpr (Or.inl rfl)))
  refine ⟨h_shape l h_l_in, h_disj l h_l_in, ?_, ?_⟩
  · -- l ∉ Block.getBlockLabels bss: from Nodup of (l :: bss-labels) ++ rest-labels
    unfold Block.getBlockLabels Block.getBlockLabels.stmtGetBlockLabels at h_nodup
    have h_left := (List.nodup_append.mp h_nodup).1
    exact (List.nodup_cons.mp h_left).1
  · -- l ∉ Block.getBlockLabels rest: from cross-list disjointness in Nodup append
    unfold Block.getBlockLabels Block.getBlockLabels.stmtGetBlockLabels at h_nodup
    have h_disj_lr := (List.nodup_append.mp h_nodup).2.2
    intro h_in
    exact h_disj_lr l (List.mem_cons.mpr (Or.inl rfl)) l h_in rfl

/-! ## Block.uniqueInits projection helpers

`Block.uniqueInits ss` is a Nodup property of the cumulative `Block.initVars ss`
list. These mechanical helpers project Nodup down to sub-lists that recursive
simulation calls produce. -/

theorem Block.uniqueInits.tail {P : PureExpr} [HasFvars P]
    {s : Stmt P (Cmd P)} {ss : List (Stmt P (Cmd P))}
    (h : Block.uniqueInits (s :: ss)) : Block.uniqueInits ss := by
  unfold Block.uniqueInits at h ⊢
  rw [Block.initVars_cons] at h
  exact (List.nodup_append.mp h).2.1

theorem Block.uniqueInits.head_stmt {P : PureExpr} [HasFvars P]
    {s : Stmt P (Cmd P)} {ss : List (Stmt P (Cmd P))}
    (h : Block.uniqueInits (s :: ss)) : (Stmt.initVars s).Nodup := by
  unfold Block.uniqueInits at h
  rw [Block.initVars_cons] at h
  exact (List.nodup_append.mp h).1

theorem Block.uniqueInits.block_body {P : PureExpr} [HasFvars P]
    {label : String} {bss : List (Stmt P (Cmd P))} {md : MetaData P}
    {rest : List (Stmt P (Cmd P))}
    (h : Block.uniqueInits (.block label bss md :: rest)) :
    Block.uniqueInits bss := by
  have h_head := Block.uniqueInits.head_stmt h
  -- Stmt.initVars (.block ...) = Block.initVars bss; so Nodup carries over.
  rw [Stmt.initVars_block] at h_head
  exact h_head

theorem Block.uniqueInits.ite_then {P : PureExpr} [HasFvars P]
    {g : ExprOrNondet P} {tss ess : List (Stmt P (Cmd P))} {md : MetaData P}
    {rest : List (Stmt P (Cmd P))}
    (h : Block.uniqueInits (.ite g tss ess md :: rest)) :
    Block.uniqueInits tss := by
  have h_head := Block.uniqueInits.head_stmt h
  -- Stmt.initVars (.ite _ tss ess _) = Block.initVars tss ++ Block.initVars ess
  rw [Stmt.initVars_ite] at h_head
  exact (List.nodup_append.mp h_head).1

theorem Block.uniqueInits.ite_else {P : PureExpr} [HasFvars P]
    {g : ExprOrNondet P} {tss ess : List (Stmt P (Cmd P))} {md : MetaData P}
    {rest : List (Stmt P (Cmd P))}
    (h : Block.uniqueInits (.ite g tss ess md :: rest)) :
    Block.uniqueInits ess := by
  have h_head := Block.uniqueInits.head_stmt h
  rw [Stmt.initVars_ite] at h_head
  exact (List.nodup_append.mp h_head).2.1

/-! ## `loopBodyNoInits` peel helpers. -/

theorem initfree_cons {P : PureExpr} [HasFvars P]
    {s : Stmt P (Cmd P)} {rest : List (Stmt P (Cmd P))}
    (h : Block.loopBodyNoInits (s :: rest) = true) :
    Stmt.loopBodyNoInits s = true ∧ Block.loopBodyNoInits rest = true := by
  simp only [Block.loopBodyNoInits, Bool.and_eq_true] at h
  exact h

theorem initfree_block {P : PureExpr} [HasFvars P]
    {lbl : String} {bss : List (Stmt P (Cmd P))} {md : MetaData P}
    (h : Stmt.loopBodyNoInits (.block lbl bss md) = true) :
    Block.loopBodyNoInits bss = true := by
  simpa [Stmt.loopBodyNoInits] using h

theorem initfree_ite {P : PureExpr} [HasFvars P]
    {g : ExprOrNondet P} {tss ess : List (Stmt P (Cmd P))} {md : MetaData P}
    (h : Stmt.loopBodyNoInits (.ite g tss ess md) = true) :
    Block.loopBodyNoInits tss = true ∧ Block.loopBodyNoInits ess = true := by
  simp only [Stmt.loopBodyNoInits, Bool.and_eq_true] at h
  exact h

/-! ## `Cmds.definedVars` distributes over `++`. -/

theorem Cmds.definedVars_append {P : PureExpr} (xs ys : List (Cmd P)) :
    Cmds.definedVars (xs ++ ys) = Cmds.definedVars xs ++ Cmds.definedVars ys := by
  induction xs with
  | nil => simp [Cmds.definedVars]
  | cons c rest ih => simp only [List.cons_append, Cmds.definedVars, ih, List.append_assoc]

/-! ## `transportShape` distributes over `++`. -/

theorem Block.transportShape_append {P : PureExpr} (xs ys : List (Stmt P (Cmd P))) :
    Block.transportShape (xs ++ ys) = (Block.transportShape xs && Block.transportShape ys) := by
  induction xs with
  | nil => simp [Block.transportShape]
  | cons x rest ih => simp only [List.cons_append, Block.transportShape, ih, Bool.and_assoc]

/-! ## An init-free (block of) statement(s) defines no variables. -/

mutual
/-- An init-free statement defines no variables. -/
theorem stmt_definedVars_nil_of_noInits {P : PureExpr} [HasFvars P] (s : Stmt P (Cmd P))
    (h_ni : Stmt.noInitsAnywhere s = true) :
    Stmt.definedVars s false = [] := by
  match s with
  | .cmd (.init _ _ _ _) => exact absurd h_ni (by simp [Stmt.noInitsAnywhere])
  | .cmd (.set _ _ _) => with_unfolding_all rfl
  | .cmd (.assert _ _ _) => with_unfolding_all rfl
  | .cmd (.check _ _ _) => with_unfolding_all rfl
  | .cmd (.assume _ _ _) => with_unfolding_all rfl
  | .cmd (.cover _ _ _) => with_unfolding_all rfl
  | .block lbl bss md =>
      rw [Stmt.definedVars]; show Block.definedVars bss false = []
      exact block_definedVars_nil_of_noInits bss
        (by simpa [Stmt.noInitsAnywhere] using h_ni)
  | .ite g tss ess md =>
      rw [Stmt.definedVars]; show Block.definedVars tss false ++ Block.definedVars ess false = []
      simp only [Stmt.noInitsAnywhere, Bool.and_eq_true] at h_ni
      rw [block_definedVars_nil_of_noInits tss h_ni.1,
          block_definedVars_nil_of_noInits ess h_ni.2]; rfl
  | .loop g m inv body md =>
      rw [Stmt.definedVars]; show Block.definedVars body false = []
      exact block_definedVars_nil_of_noInits body
        (by simpa [Stmt.noInitsAnywhere] using h_ni)
  | .exit lbl md => simp
  termination_by sizeOf s

/-- An init-free (block of) statement(s) defines no variables. -/
theorem block_definedVars_nil_of_noInits {P : PureExpr} [HasFvars P] (body : List (Stmt P (Cmd P)))
    (h_ni : Block.noInitsAnywhere body = true) :
    Block.definedVars body false = [] := by
  match body with
  | [] => with_unfolding_all rfl
  | s :: rest =>
      rw [Block.definedVars]; show Stmt.definedVars s false ++ Block.definedVars rest false = []
      simp only [Block.noInitsAnywhere, Bool.and_eq_true] at h_ni
      rw [stmt_definedVars_nil_of_noInits s h_ni.1,
          block_definedVars_nil_of_noInits rest h_ni.2]; rfl
  termination_by sizeOf body
end

/-! ## `transportShape` from the `.loop` arm Bool preconditions.

`transportShape` FOLLOWS FROM the genuine `.loop` arm Bool preconditions ALONE
(`containsNondetLoop = false`, `loopHasNoInvariants = true`, `noMeasureLoops =
true`).  Proved by mutual structural induction; each statement constructor
reduces to its sub-blocks under the corresponding Bool-walker reductions. -/
mutual
theorem Stmt.transportShape_of_arm_preconds {P : PureExpr}
    (s : Stmt P (Cmd P))
    (h_nd : Stmt.containsNondetLoop s = false)
    (h_inv : Stmt.loopHasNoInvariants s = true)
    (h_measure : Stmt.noMeasureLoops s = true) :
    Stmt.transportShape s = true := by
  match s with
  | .cmd c =>
      cases c with
      | init _ _ rhs _ => cases rhs <;> simp only [Stmt.transportShape]
      | set _ rhs _ => cases rhs <;> simp only [Stmt.transportShape]
      | assert _ _ _ => simp only [Stmt.transportShape]
      | check _ _ _ => simp only [Stmt.transportShape]
      | assume _ _ _ => simp only [Stmt.transportShape]
      | cover _ _ _ => simp only [Stmt.transportShape]
  | .block lbl bss md =>
      simp only [Stmt.transportShape]
      exact Block.transportShape_of_arm_preconds bss
        (by simpa only [Stmt.containsNondetLoop] using h_nd)
        (by simpa only [Stmt.loopHasNoInvariants] using h_inv)
        (by simpa only [Stmt.noMeasureLoops] using h_measure)
  | .ite g tss ess md =>
      simp only [Stmt.containsNondetLoop, Bool.or_eq_false_iff] at h_nd
      simp only [Stmt.loopHasNoInvariants, Bool.and_eq_true] at h_inv
      simp only [Stmt.noMeasureLoops, Bool.and_eq_true] at h_measure
      have h_t := Block.transportShape_of_arm_preconds tss h_nd.1 h_inv.1 h_measure.1
      have h_e := Block.transportShape_of_arm_preconds ess h_nd.2 h_inv.2 h_measure.2
      cases g <;>
        simp only [Stmt.transportShape, Bool.and_eq_true] <;> exact ⟨h_t, h_e⟩
  | .loop g m inv body md =>
      cases g with
      | nondet => exact absurd h_nd (by simp [Stmt.containsNondetLoop])
      | det g' =>
        have h_m : m = none := by
          rw [Stmt.noMeasureLoops, Bool.and_eq_true] at h_measure
          exact Option.isNone_iff_eq_none.mp h_measure.1
        have h_inv_nil : inv = [] := by
          rw [Stmt.loopHasNoInvariants, Bool.and_eq_true] at h_inv
          exact List.isEmpty_iff.mp h_inv.1
        subst h_m; subst h_inv_nil
        simp only [Stmt.transportShape]
        exact Block.transportShape_of_arm_preconds body
          (by simpa only [Stmt.containsNondetLoop] using h_nd)
          (by rw [Stmt.loopHasNoInvariants, Bool.and_eq_true] at h_inv; exact h_inv.2)
          (by rw [Stmt.noMeasureLoops, Bool.and_eq_true] at h_measure; exact h_measure.2)
  | .exit lbl md => simp only [Stmt.transportShape]
  termination_by sizeOf s

theorem Block.transportShape_of_arm_preconds {P : PureExpr}
    (ss : List (Stmt P (Cmd P)))
    (h_nd : Block.containsNondetLoop ss = false)
    (h_inv : Block.loopHasNoInvariants ss = true)
    (h_measure : Block.noMeasureLoops ss = true) :
    Block.transportShape ss = true := by
  match ss with
  | [] => simp only [Block.transportShape]
  | s :: rest =>
      simp only [Block.containsNondetLoop, Bool.or_eq_false_iff] at h_nd
      simp only [Block.loopHasNoInvariants, Bool.and_eq_true] at h_inv
      simp only [Block.noMeasureLoops, Bool.and_eq_true] at h_measure
      simp only [Block.transportShape, Bool.and_eq_true]
      exact ⟨Stmt.transportShape_of_arm_preconds s h_nd.1 h_inv.1 h_measure.1,
             Block.transportShape_of_arm_preconds rest h_nd.2 h_inv.2 h_measure.2⟩
  termination_by sizeOf ss
end

/-! ## Freshness / shape-freedom predicate property lemmas

Property lemmas over the `namesFreshInExprs`, `namesFreshInRhsExprs`, and
`exprsShapeFree` predicate families (defined in `Strata.DL.Imperative.Stmt`).
Each leaf freshness condition is a `List.Disj`, so many lemmas reduce to the
`List.Disj` API. -/

mutual

/-- The full `namesFreshInExprs` implies the RHS-only relaxation: the RHS-only
predicate checks a subset of `getVars`'s positions, and `namesFreshInExprs` is
disjointness from all of `getVars`. -/
theorem Stmt.namesFreshInRhsExprs_of_namesFreshInExprs {P : PureExpr} [HasFvars P]
    (names : List P.Ident) (s : Stmt P (Cmd P))
    (h : Stmt.namesFreshInExprs names s) :
    Stmt.namesFreshInRhsExprs names s := by
  match s with
  | .cmd (.init _ _ rhs _) => simpa only [Stmt.namesFreshInRhsExprs] using
      (by simpa only [Stmt.namesFreshInExprs, Stmt.getVars, HasVarsImp.readVars, Cmd.getVars] using h)
  | .cmd (.set _ rhs _) =>
      simp only [Stmt.namesFreshInRhsExprs]
      simp only [Stmt.namesFreshInExprs, Stmt.getVars, HasVarsImp.readVars, Cmd.getVars] at h
      exact fun a ha hmem => h ha (List.mem_append.mpr (Or.inr hmem))
  | .cmd (.assert _ e _) => simpa only [Stmt.namesFreshInRhsExprs] using
      (by simpa only [Stmt.namesFreshInExprs, Stmt.getVars, HasVarsImp.readVars, Cmd.getVars] using h)
  | .cmd (.check _ e _) => simpa only [Stmt.namesFreshInRhsExprs] using
      (by simpa only [Stmt.namesFreshInExprs, Stmt.getVars, HasVarsImp.readVars, Cmd.getVars]
        using h)
  | .cmd (.assume _ e _) => simpa only [Stmt.namesFreshInRhsExprs] using
      (by simpa only [Stmt.namesFreshInExprs, Stmt.getVars, HasVarsImp.readVars, Cmd.getVars] using h)
  | .cmd (.cover _ e _) => simpa only [Stmt.namesFreshInRhsExprs] using
      (by simpa only [Stmt.namesFreshInExprs, Stmt.getVars, HasVarsImp.readVars, Cmd.getVars] using h)
  | .block _ bss _ =>
      simp only [Stmt.namesFreshInExprs, Stmt.getVars] at h
      simp only [Stmt.namesFreshInRhsExprs]
      exact Block.namesFreshInRhsExprs_of_namesFreshInExprs names bss h
  | .ite g tss ess _ =>
      simp only [Stmt.namesFreshInExprs, Stmt.getVars] at h
      simp only [Stmt.namesFreshInRhsExprs]
      refine ⟨Block.namesFreshInRhsExprs_of_namesFreshInExprs names tss ?_,
              Block.namesFreshInRhsExprs_of_namesFreshInExprs names ess ?_⟩
      · exact fun a ha hmem => h ha (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hmem))))
      · exact fun a ha hmem => h ha (List.mem_append.mpr (Or.inr hmem))
  | .loop g m inv body _ =>
      simp only [Stmt.namesFreshInExprs, Stmt.getVars] at h
      simp only [Stmt.namesFreshInRhsExprs]
      exact Block.namesFreshInRhsExprs_of_namesFreshInExprs names body
        (fun a ha hmem => h ha (List.mem_append.mpr (Or.inr hmem)))
  | .exit _ _ => simp only [Stmt.namesFreshInRhsExprs]
  termination_by sizeOf s

theorem Block.namesFreshInRhsExprs_of_namesFreshInExprs {P : PureExpr} [HasFvars P]
    (names : List P.Ident) (ss : List (Stmt P (Cmd P)))
    (h : Block.namesFreshInExprs names ss) :
    Block.namesFreshInRhsExprs names ss := by
  match ss with
  | [] => simp only [Block.namesFreshInRhsExprs]
  | s :: rest =>
      simp only [Block.namesFreshInExprs, Block.getVars] at h
      simp only [Block.namesFreshInRhsExprs]
      exact ⟨Stmt.namesFreshInRhsExprs_of_namesFreshInExprs names s
               (fun a ha hmem => h ha (List.mem_append.mpr (Or.inl hmem))),
             Block.namesFreshInRhsExprs_of_namesFreshInExprs names rest
               (fun a ha hmem => h ha (List.mem_append.mpr (Or.inr hmem)))⟩
  termination_by sizeOf ss

end

mutual
/-- `namesFreshInRhsExprs` is monotone in the `names` subset relation: a
smaller name list is a weaker requirement. -/
theorem Stmt.namesFreshInRhsExprs_subset {P : PureExpr}
    [HasFvars P] {names₁ names₂ : List P.Ident}
    (h_sub : names₁ ⊆ names₂)
    (s : Stmt P (Cmd P))
    (h : Stmt.namesFreshInRhsExprs names₂ s) :
    Stmt.namesFreshInRhsExprs names₁ s := by
  cases s with
  | cmd c =>
    cases c <;>
      · simp only [Stmt.namesFreshInRhsExprs] at h ⊢
        exact List.Disjoint_Subset_left h h_sub
  | block lbl bss md =>
    simp only [Stmt.namesFreshInRhsExprs] at h ⊢
    exact Block.namesFreshInRhsExprs_subset h_sub bss h
  | ite g tss ess md =>
    simp only [Stmt.namesFreshInRhsExprs] at h ⊢
    exact ⟨Block.namesFreshInRhsExprs_subset h_sub tss h.1,
           Block.namesFreshInRhsExprs_subset h_sub ess h.2⟩
  | loop g m inv body md =>
    simp only [Stmt.namesFreshInRhsExprs] at h ⊢
    exact Block.namesFreshInRhsExprs_subset h_sub body h
  | exit lbl md => simp only [Stmt.namesFreshInRhsExprs]
  termination_by sizeOf s

theorem Block.namesFreshInRhsExprs_subset {P : PureExpr}
    [HasFvars P] {names₁ names₂ : List P.Ident}
    (h_sub : names₁ ⊆ names₂)
    (ss : List (Stmt P (Cmd P)))
    (h : Block.namesFreshInRhsExprs names₂ ss) :
    Block.namesFreshInRhsExprs names₁ ss := by
  match ss with
  | [] => simp only [Block.namesFreshInRhsExprs]
  | s :: rest =>
    simp only [Block.namesFreshInRhsExprs] at h ⊢
    exact ⟨Stmt.namesFreshInRhsExprs_subset h_sub s h.1,
           Block.namesFreshInRhsExprs_subset h_sub rest h.2⟩
  termination_by sizeOf ss
end

/-- `Block.namesFreshInRhsExprs` distributes over `++`. -/
theorem Block.namesFreshInRhsExprs_append {P : PureExpr}
    [HasFvars P] {names : List P.Ident}
    (xs ys : List (Stmt P (Cmd P)))
    (hx : Block.namesFreshInRhsExprs names xs)
    (hy : Block.namesFreshInRhsExprs names ys) :
    Block.namesFreshInRhsExprs names (xs ++ ys) := by
  induction xs with
  | nil => simpa only [List.nil_append] using hy
  | cons x rest ih =>
    simp only [Block.namesFreshInRhsExprs] at hx
    simp only [List.cons_append, Block.namesFreshInRhsExprs]
    exact ⟨hx.1, ih hx.2⟩

mutual
/-- The empty name list is RHS-fresh in every statement. -/
theorem Stmt.namesFreshInRhsExprs_nil {P : PureExpr} [HasFvars P] (s : Stmt P (Cmd P)) :
    Stmt.namesFreshInRhsExprs (P := P) [] s := by
  cases s with
  | cmd c => cases c <;> (simp only [Stmt.namesFreshInRhsExprs]; exact List.Disjoint_nil_left _)
  | block lbl bss md =>
    simp only [Stmt.namesFreshInRhsExprs]; exact Block.namesFreshInRhsExprs_nil bss
  | ite g tss ess md =>
    simp only [Stmt.namesFreshInRhsExprs]
    exact ⟨Block.namesFreshInRhsExprs_nil tss, Block.namesFreshInRhsExprs_nil ess⟩
  | loop g m inv body md =>
    simp only [Stmt.namesFreshInRhsExprs]; exact Block.namesFreshInRhsExprs_nil body
  | exit lbl md => simp only [Stmt.namesFreshInRhsExprs]
  termination_by sizeOf s

theorem Block.namesFreshInRhsExprs_nil {P : PureExpr} [HasFvars P] (ss : List (Stmt P (Cmd P))) :
    Block.namesFreshInRhsExprs (P := P) [] ss := by
  match ss with
  | [] => simp only [Block.namesFreshInRhsExprs]
  | s :: rest =>
    simp only [Block.namesFreshInRhsExprs]
    exact ⟨Stmt.namesFreshInRhsExprs_nil s, Block.namesFreshInRhsExprs_nil rest⟩
  termination_by sizeOf ss
end

mutual
/-- `namesFreshInRhsExprs` over a `cons` name list splits as the head-singleton
freshness and the tail freshness (each leaf `List.Disj (hd :: tl) vars`
splits as `hd ∉ vars ∧ List.Disj tl vars`). -/
theorem Stmt.namesFreshInRhsExprs_cons_names {P : PureExpr}
    [HasFvars P] (hd : P.Ident) (tl : List P.Ident) (s : Stmt P (Cmd P))
    (h_hd : Stmt.namesFreshInRhsExprs (P := P) [hd] s)
    (h_tl : Stmt.namesFreshInRhsExprs (P := P) tl s) :
    Stmt.namesFreshInRhsExprs (P := P) (hd :: tl) s := by
  cases s with
  | cmd c =>
    cases c <;>
      · simp only [Stmt.namesFreshInRhsExprs] at h_hd h_tl ⊢
        exact List.Disjoint_cons_left.mpr ⟨List.Disjoint_singleton_left.mp h_hd, h_tl⟩
  | block lbl bss md =>
    simp only [Stmt.namesFreshInRhsExprs] at h_hd h_tl ⊢
    exact Block.namesFreshInRhsExprs_cons_names hd tl bss h_hd h_tl
  | ite g tss ess md =>
    simp only [Stmt.namesFreshInRhsExprs] at h_hd h_tl ⊢
    exact ⟨Block.namesFreshInRhsExprs_cons_names hd tl tss h_hd.1 h_tl.1,
           Block.namesFreshInRhsExprs_cons_names hd tl ess h_hd.2 h_tl.2⟩
  | loop g m inv body md =>
    simp only [Stmt.namesFreshInRhsExprs] at h_hd h_tl ⊢
    exact Block.namesFreshInRhsExprs_cons_names hd tl body h_hd h_tl
  | exit lbl md => simp only [Stmt.namesFreshInRhsExprs]
  termination_by sizeOf s

theorem Block.namesFreshInRhsExprs_cons_names {P : PureExpr}
    [HasFvars P] (hd : P.Ident) (tl : List P.Ident) (ss : List (Stmt P (Cmd P)))
    (h_hd : Block.namesFreshInRhsExprs (P := P) [hd] ss)
    (h_tl : Block.namesFreshInRhsExprs (P := P) tl ss) :
    Block.namesFreshInRhsExprs (P := P) (hd :: tl) ss := by
  match ss with
  | [] => simp only [Block.namesFreshInRhsExprs]
  | s :: rest =>
    simp only [Block.namesFreshInRhsExprs] at h_hd h_tl ⊢
    exact ⟨Stmt.namesFreshInRhsExprs_cons_names hd tl s h_hd.1 h_tl.1,
           Block.namesFreshInRhsExprs_cons_names hd tl rest h_hd.2 h_tl.2⟩
  termination_by sizeOf ss
end

/-- Assemble `namesFreshInRhsExprs names ss` from per-name singleton facts. -/
theorem Block.namesFreshInRhsExprs_of_forall_mem {P : PureExpr}
    [HasFvars P] (names : List P.Ident) (ss : List (Stmt P (Cmd P)))
    (h : ∀ z ∈ names, Block.namesFreshInRhsExprs (P := P) [z] ss) :
    Block.namesFreshInRhsExprs (P := P) names ss := by
  induction names with
  | nil => exact Block.namesFreshInRhsExprs_nil ss
  | cons hd tl ih =>
    exact Block.namesFreshInRhsExprs_cons_names hd tl ss
      (h hd (List.mem_cons_self ..)) (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))

/-- A `.cmd (init _ _ .nondet _)` has an empty-vars RHS, so any names list is
RHS-fresh in it. -/
theorem Stmt.namesFreshInRhsExprs_cmd_init_nondet {P : PureExpr}
    [HasFvars P] (names : List P.Ident) (ident : P.Ident)
    (ty : P.Ty) (md : MetaData P) :
    Stmt.namesFreshInRhsExprs (P := P) names
      (Stmt.cmd (HasInit.init ident ty ExprOrNondet.nondet md)) := by
  show Stmt.namesFreshInRhsExprs (P := P) names
    (Stmt.cmd (Cmd.init ident ty ExprOrNondet.nondet md))
  simp only [Stmt.namesFreshInRhsExprs, ExprOrNondet.getVars]
  intro z _ hz; simp only [List.not_mem_nil] at hz

/-- A `.cmd (havoc _)` has an empty-vars RHS, so any names list is RHS-fresh in
it. -/
theorem Stmt.namesFreshInRhsExprs_cmd_havoc {P : PureExpr}
    [HasFvars P] (names : List P.Ident) (ident : P.Ident)
    (md : MetaData P) :
    Stmt.namesFreshInRhsExprs (P := P) names
      (Stmt.cmd (HasHavoc.havoc ident md)) := by
  show Stmt.namesFreshInRhsExprs (P := P) names
    (Stmt.cmd (Cmd.set (P.ofIdent ident) ExprOrNondet.nondet md))
  simp only [Stmt.namesFreshInRhsExprs, ExprOrNondet.getVars]
  intro z _ hz; simp only [List.not_mem_nil] at hz

/-- The empty name list is fresh in every statement's expressions:
`namesFreshInExprs` is `List.Disj [] _`, which holds vacuously. -/
theorem Stmt.namesFreshInExprs_nil {P : PureExpr} [HasFvars P] (s : Stmt P (Cmd P)) :
    Stmt.namesFreshInExprs (P := P) [] s :=
  List.Disjoint_nil_left _

theorem Block.namesFreshInExprs_nil {P : PureExpr} [HasFvars P] (ss : List (Stmt P (Cmd P))) :
    Block.namesFreshInExprs (P := P) [] ss :=
  List.Disjoint_nil_left _

/-- Local helper: every `Q`-kind name is fresh in a read-var set, given that set
contains no `Q`-kind ident. -/
private theorem disjoint_of_shapefree_leaf {P : PureExpr} [HasIdent P]
    {Q : String → Prop} {names : List P.Ident} {vars : List P.Ident}
    (h_names_suffix : ∀ z ∈ names, ∃ str : String, z = HasIdent.ident str ∧ Q str)
    (h_sf : ∀ str : String, Q str → HasIdent.ident (P := P) str ∉ vars) :
    List.Disj names vars := by
  intro z hz hzv
  obtain ⟨str, h_eq, h_suf⟩ := h_names_suffix z hz
  exact (h_eq ▸ h_sf str h_suf) hzv

/-- `names` fresh in `s`'s expressions is now *definitionally* disjointness from
`s`'s read-var set `Stmt.getVars s`. -/
private theorem Stmt.namesFreshInExprs_of_disjoint_getVars {P : PureExpr}
    [HasIdent P] [HasFvars P] {names : List P.Ident}
    (s : Stmt P (Cmd P))
    (h : List.Disj names (Stmt.getVars s)) :
    Stmt.namesFreshInExprs names s := h

private theorem Block.namesFreshInExprs_of_disjoint_getVars {P : PureExpr}
    [HasIdent P] [HasFvars P] {names : List P.Ident}
    (ss : List (Stmt P (Cmd P)))
    (h : List.Disj names (Block.getVars ss)) :
    Block.namesFreshInExprs names ss := h

/-- `exprsShapeFree s` plus "every `names` element is a `Q`-kind ident"
implies `names` is fresh in `s`'s expressions. -/
private theorem Stmt.namesFreshInExprs_of_exprsShapeFree {P : PureExpr}
    [HasIdent P] [HasFvars P] {Q : String → Prop} {names : List P.Ident}
    (h_names_suffix : ∀ z ∈ names,
      ∃ str : String, z = HasIdent.ident str ∧ Q str)
    (s : Stmt P (Cmd P))
    (h : Stmt.exprsShapeFree (P := P) Q s) :
    Stmt.namesFreshInExprs names s :=
  Stmt.namesFreshInExprs_of_disjoint_getVars s
    (disjoint_of_shapefree_leaf h_names_suffix h)

private theorem Block.namesFreshInExprs_of_exprsShapeFree {P : PureExpr}
    [HasIdent P] [HasFvars P] {Q : String → Prop} {names : List P.Ident}
    (h_names_suffix : ∀ z ∈ names,
      ∃ str : String, z = HasIdent.ident str ∧ Q str)
    (ss : List (Stmt P (Cmd P)))
    (h : Block.exprsShapeFree (P := P) Q ss) :
    Block.namesFreshInExprs names ss :=
  Block.namesFreshInExprs_of_disjoint_getVars ss
    (disjoint_of_shapefree_leaf h_names_suffix h)

/-- Public form: `exprsShapeFree ss` plus `Q`-kind `names` give freshness in
exprs.  Re-exported (non-`private`) so the `.loop` arm's `h_B_fresh` discharge
in the WF layer can consume it. -/
theorem Block.namesFreshInExprs_of_exprsShapeFree' {P : PureExpr}
    [HasIdent P] [HasFvars P] {Q : String → Prop} {names : List P.Ident}
    (h_names_suffix : ∀ z ∈ names,
      ∃ str : String, z = HasIdent.ident str ∧ Q str)
    (ss : List (Stmt P (Cmd P)))
    (h : Block.exprsShapeFree (P := P) Q ss) :
    Block.namesFreshInExprs names ss :=
  Block.namesFreshInExprs_of_exprsShapeFree h_names_suffix ss h

/-! ### `exprsShapeFree` arm characterizations

`Stmt/Block.exprsShapeFree` are now defined flat over `Stmt.getVars`/`Block.getVars`.
These `iff`s recover the per-constructor recursive shape (matching how `getVars`
distributes over `++`/`flatMap`), so downstream proofs can reason arm-by-arm. -/

theorem Block.exprsShapeFree_nil {P : PureExpr} [HasIdent P] [HasFvars P]
    [HasVarsImp P (Cmd P)] {Q : String → Prop} :
    Block.exprsShapeFree (P := P) Q [] := by
  intro str _ hmem; simp only [Block.getVars] at hmem; exact absurd hmem List.not_mem_nil

theorem Block.exprsShapeFree_cons_iff {P : PureExpr} [HasIdent P] [HasFvars P]
    [HasVarsImp P (Cmd P)] {Q : String → Prop} {s : Stmt P (Cmd P)}
    {rest : List (Stmt P (Cmd P))} :
    Block.exprsShapeFree (P := P) Q (s :: rest) ↔
      Stmt.exprsShapeFree (P := P) Q s ∧ Block.exprsShapeFree (P := P) Q rest := by
  constructor
  · intro h
    exact ⟨fun str hQ hmem => h str hQ (by simp only [Block.getVars]; exact List.mem_append.mpr (Or.inl hmem)),
           fun str hQ hmem => h str hQ (by simp only [Block.getVars]; exact List.mem_append.mpr (Or.inr hmem))⟩
  · rintro ⟨h_s, h_rest⟩ str hQ hmem
    simp only [Block.getVars] at hmem
    rcases List.mem_append.mp hmem with hh | ht
    · exact h_s str hQ hh
    · exact h_rest str hQ ht

theorem Block.exprsShapeFree_singleton {P : PureExpr} [HasIdent P] [HasFvars P]
    [HasVarsImp P (Cmd P)] {Q : String → Prop} {s : Stmt P (Cmd P)} :
    Block.exprsShapeFree (P := P) Q [s] ↔ Stmt.exprsShapeFree (P := P) Q s :=
  Block.exprsShapeFree_cons_iff.trans (and_iff_left Block.exprsShapeFree_nil)

/-- `Block.exprsShapeFree Q` distributes over list append. -/
theorem Block.exprsShapeFree_append {P : PureExpr} [HasIdent P] [HasVarsImp P (Cmd P)] [HasFvars P] {Q : String → Prop}
    (xs ys : List (Stmt P (Cmd P)))
    (h : Block.exprsShapeFree (P := P) Q xs ∧ Block.exprsShapeFree (P := P) Q ys) :
    Block.exprsShapeFree (P := P) Q (xs ++ ys) := by
  induction xs with
  | nil => simpa only [List.nil_append] using h.2
  | cons x rest ih =>
      rw [List.cons_append, Block.exprsShapeFree_cons_iff]
      rw [Block.exprsShapeFree_cons_iff] at h
      exact ⟨h.1.1, ih ⟨h.1.2, h.2⟩⟩

theorem Stmt.exprsShapeFree_cmd {P : PureExpr} [HasIdent P] [HasFvars P]
    [HasVarsImp P (Cmd P)] {Q : String → Prop} {c : Cmd P} :
    Stmt.exprsShapeFree (P := P) Q (.cmd c) ↔
      (∀ str : String, Q str → HasIdent.ident (P := P) str ∉ Cmd.getVars c) := by
  constructor
  · intro h str hQ hmem
    exact h str hQ (by simp only [Stmt.getVars, HasVarsImp.readVars]; exact hmem)
  · intro h str hQ hmem
    simp only [Stmt.getVars, HasVarsImp.readVars] at hmem
    exact h str hQ hmem

/-- A `.cmd (init _ _ .nondet _)` reads nothing, so it is `exprsShapeFree`. -/
theorem Stmt.exprsShapeFree_cmd_init_nondet {P : PureExpr} [HasIdent P]
    [HasFvars P] {Q : String → Prop} (ident : P.Ident)
    (ty : P.Ty) (md : MetaData P) :
    Stmt.exprsShapeFree (P := P) Q (Stmt.cmd (HasInit.init ident ty ExprOrNondet.nondet md)) := by
  show Stmt.exprsShapeFree (P := P) Q (Stmt.cmd (Cmd.init ident ty ExprOrNondet.nondet md))
  rw [Stmt.exprsShapeFree_cmd]
  simp only [Cmd.getVars, ExprOrNondet.getVars]
  exact fun str _ hmem => absurd hmem List.not_mem_nil

/-- A `.cmd (havoc _)` reads nothing, so it is `exprsShapeFree`. -/
theorem Stmt.exprsShapeFree_cmd_havoc {P : PureExpr} [HasIdent P]
    [HasFvars P] {Q : String → Prop} (ident : P.Ident)
    (md : MetaData P) :
    Stmt.exprsShapeFree (P := P) Q (Stmt.cmd (HasHavoc.havoc ident md)) := by
  show Stmt.exprsShapeFree (P := P) Q (Stmt.cmd (Cmd.set (P.ofIdent ident) ExprOrNondet.nondet md))
  rw [Stmt.exprsShapeFree_cmd]
  simp only [Cmd.getVars, ExprOrNondet.getVars, P.locFvars_ofIdent, List.append_nil]
  exact fun str _ hmem => absurd hmem List.not_mem_nil

theorem Stmt.exprsShapeFree_block {P : PureExpr} [HasIdent P] [HasFvars P]
    [HasVarsImp P (Cmd P)] {Q : String → Prop} {lbl : String}
    {bss : List (Stmt P (Cmd P))} {md : MetaData P} :
    Stmt.exprsShapeFree (P := P) Q (.block lbl bss md) ↔ Block.exprsShapeFree (P := P) Q bss := by
  constructor
  · intro h str hQ hmem; exact h str hQ (by simp only [Stmt.getVars]; exact hmem)
  · intro h str hQ hmem; simp only [Stmt.getVars] at hmem; exact h str hQ hmem

theorem Stmt.exprsShapeFree_ite {P : PureExpr} [HasIdent P] [HasFvars P]
    [HasVarsImp P (Cmd P)] {Q : String → Prop} {g : ExprOrNondet P}
    {tss ess : List (Stmt P (Cmd P))} {md : MetaData P} :
    Stmt.exprsShapeFree (P := P) Q (.ite g tss ess md) ↔
      (∀ str : String, Q str → HasIdent.ident (P := P) str ∉ ExprOrNondet.getVars g) ∧
      Block.exprsShapeFree (P := P) Q tss ∧ Block.exprsShapeFree (P := P) Q ess := by
  simp only [Stmt.exprsShapeFree, Block.exprsShapeFree, Stmt.getVars]
  constructor
  · intro h
    refine ⟨fun str hQ hmem => h str hQ (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hmem)))),
            fun str hQ hmem => h str hQ (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hmem)))),
            fun str hQ hmem => h str hQ (List.mem_append.mpr (Or.inr hmem))⟩
  · rintro ⟨h_g, h_t, h_e⟩ str hQ hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · rcases List.mem_append.mp h1 with hg | ht
      · exact h_g str hQ hg
      · exact h_t str hQ ht
    · exact h_e str hQ h2

theorem Stmt.exprsShapeFree_loop {P : PureExpr} [HasIdent P] [HasFvars P]
    [HasVarsImp P (Cmd P)] {Q : String → Prop} {g : ExprOrNondet P}
    {m : Option P.Expr} {inv : List (String × P.Expr)}
    {body : List (Stmt P (Cmd P))} {md : MetaData P} :
    Stmt.exprsShapeFree (P := P) Q (.loop g m inv body md) ↔
      (∀ str : String, Q str → HasIdent.ident (P := P) str ∉ ExprOrNondet.getVars g) ∧
      (∀ str : String, Q str → HasIdent.ident (P := P) str ∉ (m.map HasFvars.getFvars).getD []) ∧
      (∀ p ∈ inv, ∀ str : String, Q str → HasIdent.ident (P := P) str ∉ HasFvars.getFvars p.snd) ∧
      Block.exprsShapeFree (P := P) Q body := by
  simp only [Stmt.exprsShapeFree, Block.exprsShapeFree, Stmt.getVars]
  constructor
  · intro h
    refine ⟨fun str hQ hmem => h str hQ (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hmem)))))),
            fun str hQ hmem => h str hQ (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hmem)))))),
            fun p hp str hQ hmem => h str hQ (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨p, hp, hmem⟩))))),
            fun str hQ hmem => h str hQ (List.mem_append.mpr (Or.inr hmem))⟩
  · rintro ⟨h_g, h_m, h_inv, h_body⟩ str hQ hmem
    rcases List.mem_append.mp hmem with h1 | hbody
    · rcases List.mem_append.mp h1 with h2 | hinv
      · rcases List.mem_append.mp h2 with hg | hm
        · exact h_g str hQ hg
        · exact h_m str hQ hm
      · obtain ⟨p, hp, hpmem⟩ := List.mem_flatMap.mp hinv
        exact h_inv p hp str hQ hpmem
    · exact h_body str hQ hbody

/-! ## Shape predicates on a `.cmd`-only block (`cs.map Stmt.cmd`)

A list of bare commands lifted to statements via `Stmt.cmd` trivially satisfies
the structural shape predicates, since each `.cmd` leaf discharges the per-stmt
obligation and the block predicate folds over nil/cons. -/

/-- A block predicate that folds over nil/cons and holds on every `.cmd` leaf
holds on any `.cmd`-only block `cs.map Stmt.cmd`. -/
theorem block_pred_map_cmd_true {P : PureExpr}
    (blockP : List (Stmt P (Cmd P)) → Bool) (stmtP : Stmt P (Cmd P) → Bool)
    (hnil : blockP [] = true)
    (hcons : ∀ s rest, blockP (s :: rest) = (stmtP s && blockP rest))
    (hcmd : ∀ c, stmtP (Stmt.cmd c) = true)
    (cs : List (Cmd P)) :
    blockP (cs.map Stmt.cmd) = true := by
  induction cs with
  | nil => simpa using hnil
  | cons c rest ih => rw [List.map_cons, hcons, hcmd, ih]; rfl

/-- `Block.initVars` of a `.cmd`-only block is the commands' `definedVars`. -/
theorem Block.initVars_map_cmd {P : PureExpr} [HasFvars P] (cs : List (Cmd P)) :
    Block.initVars (cs.map Stmt.cmd) = Cmds.definedVars cs := by
  induction cs with
  | nil => simp [Block.initVars, Cmds.definedVars]
  | cons c rest ih =>
    simp only [List.map_cons, Block.initVars_cons, Cmds.definedVars]
    rw [ih]; congr 1 <;> (cases c <;> simp [Stmt.initVars, Cmd.definedVars, HasVarsImp.definedVars])

/-- A `.cmd`-only block has `transportShape`. -/
theorem Block.transportShape_map_cmd {P : PureExpr} (cs : List (Cmd P)) :
    Block.transportShape (cs.map (Stmt.cmd : Cmd P → Stmt P (Cmd P))) = true :=
  block_pred_map_cmd_true Block.transportShape Stmt.transportShape (by simp [Block.transportShape])
    (fun _ _ => by simp [Block.transportShape])
    (fun c => by
      cases c with
      | init _ _ e _ => cases e <;> simp [Stmt.transportShape]
      | set _ e _ => cases e <;> simp [Stmt.transportShape]
      | assert _ _ _ => simp [Stmt.transportShape]
      | check _ _ _ => simp [Stmt.transportShape]
      | assume _ _ _ => simp [Stmt.transportShape]
      | cover _ _ _ => simp [Stmt.transportShape]) cs

/-- A `.cmd`-only block has `loopBodyNoInits`. -/
theorem Block.loopBodyNoInits_map_cmd' {P : PureExpr} [HasFvars P] (cs : List (Cmd P)) :
    Block.loopBodyNoInits (cs.map (Stmt.cmd : Cmd P → Stmt P (Cmd P))) = true :=
  block_pred_map_cmd_true Block.loopBodyNoInits Stmt.loopBodyNoInits
      (by simp [Block.loopBodyNoInits])
    (fun _ _ => by simp [Block.loopBodyNoInits]) (fun _ => by simp [Stmt.loopBodyNoInits]) cs

/-- A `.cmd`-only block has `noNondetGuards`. -/
theorem Block.noNondetGuards_map_cmd' {P : PureExpr} (cs : List (Cmd P)) :
    Block.noNondetGuards (cs.map (Stmt.cmd : Cmd P → Stmt P (Cmd P))) = true :=
  block_pred_map_cmd_true Block.noNondetGuards Stmt.noNondetGuards (by simp [Block.noNondetGuards])
    (fun _ _ => by simp [Block.noNondetGuards]) (fun _ => by simp [Stmt.noNondetGuards]) cs

/-- A `.cmd`-only block has `loopHasNoInvariants`. -/
theorem Block.loopHasNoInvariants_map_cmd' {P : PureExpr} (cs : List (Cmd P)) :
    Block.loopHasNoInvariants (cs.map (Stmt.cmd : Cmd P → Stmt P (Cmd P))) = true :=
  block_pred_map_cmd_true Block.loopHasNoInvariants Stmt.loopHasNoInvariants
    (by simp [Block.loopHasNoInvariants])
    (fun _ _ => by simp [Block.loopHasNoInvariants])
    (fun _ => by simp [Stmt.loopHasNoInvariants]) cs

/-- A `.cmd`-only block has `noMeasureLoops`. -/
theorem Block.noMeasureLoops_map_cmd' {P : PureExpr} (cs : List (Cmd P)) :
    Block.noMeasureLoops (cs.map (Stmt.cmd : Cmd P → Stmt P (Cmd P))) = true :=
  block_pred_map_cmd_true Block.noMeasureLoops Stmt.noMeasureLoops
    (by simp [Block.noMeasureLoops])
    (fun _ _ => by simp [Block.noMeasureLoops])
    (fun _ => by simp [Stmt.noMeasureLoops]) cs

/-! ## `mapExprM` at the identity monad computes `mapExpr`

`Stmt.mapExprM`/`Block.mapExprM` (defined in `Strata.DL.Imperative.Stmt`) are the
monadic generalizations of the pure `Stmt.mapExpr`/`Block.mapExpr`.  Instantiated
at the identity monad `Id`, they compute exactly their pure counterparts, so any
reasoning about the pure walkers transfers to the trivial-effect instance of the
monadic ones (and vice versa):

- `Stmt.mapExpr_eq_mapExprM` — `Stmt.mapExpr f c s = Stmt.mapExprM (M := Id) f c s`.
- `Block.mapExpr_eq_mapExprM` — the block-level analogue.

The two supporting lemmas `optionMapM_Id`/`listMapM_Id` discharge the
`Option.mapM`/`List.mapM` sub-traversals over a loop's measure and invariants —
the only positions where `mapExprM` threads the monad through a container. -/

/-- Monadic mapping over an option in the trivial (identity) monad reduces to
    pure mapping — the monadic wrapper is a no-op. -/
private theorem optionMapM_Id {α β : Type _} (g : α → Id β) (o : Option α) :
    Option.mapM g o = Option.map g o := by
  cases o <;> rfl

/-- Monadic mapping over a list in the trivial (identity) monad reduces to pure
    mapping — the monadic wrapper is a no-op. -/
private theorem listMapM_Id {α β : Type _} (g : α → Id β) (l : List α) :
    List.mapM g l = List.map g l := by
  induction l with
  | nil => rfl
  | cons a as ih => rw [List.mapM_cons, ih]; rfl

mutual
/-- `Stmt.mapExprM` at the identity monad `Id` computes the pure `Stmt.mapExpr`:
    rewriting a statement's expressions with a pure function is the trivial-effect
    instance of the monadic walker. -/
theorem Stmt.mapExpr_eq_mapExprM (fExpr : P.Expr → P.Expr) (mapCmd : C → C) (s : Stmt P C) :
    Stmt.mapExpr fExpr mapCmd s = Stmt.mapExprM (M := Id) fExpr mapCmd s := by
  match s with
  | .cmd c => simp only [Stmt.mapExpr, Stmt.mapExprM]; rfl
  | .block l ss md =>
      simp only [Stmt.mapExpr, Stmt.mapExprM]
      rw [Block.mapExpr_eq_mapExprM fExpr mapCmd ss]; rfl
  | .ite (.det c) tss ess md =>
      simp only [Stmt.mapExpr, Stmt.mapExprM]
      rw [Block.mapExpr_eq_mapExprM fExpr mapCmd tss,
          Block.mapExpr_eq_mapExprM fExpr mapCmd ess]; rfl
  | .ite .nondet tss ess md =>
      simp only [Stmt.mapExpr, Stmt.mapExprM]
      rw [Block.mapExpr_eq_mapExprM fExpr mapCmd tss,
          Block.mapExpr_eq_mapExprM fExpr mapCmd ess]; rfl
  | .loop (.det g) measure inv body md =>
      simp only [Stmt.mapExpr, Stmt.mapExprM]
      rw [Block.mapExpr_eq_mapExprM fExpr mapCmd body, optionMapM_Id, listMapM_Id]; rfl
  | .loop .nondet measure inv body md =>
      simp only [Stmt.mapExpr, Stmt.mapExprM]
      rw [Block.mapExpr_eq_mapExprM fExpr mapCmd body, optionMapM_Id, listMapM_Id]; rfl
  | .exit l md => simp only [Stmt.mapExpr, Stmt.mapExprM]; rfl
  termination_by sizeOf s

/-- `Block.mapExprM` at the identity monad `Id` computes the pure `Block.mapExpr`:
    rewriting a block's expressions with a pure function is the trivial-effect
    instance of the monadic walker. -/
theorem Block.mapExpr_eq_mapExprM (fExpr : P.Expr → P.Expr) (mapCmd : C → C) (ss : Block P C) :
    Block.mapExpr fExpr mapCmd ss = Block.mapExprM (M := Id) fExpr mapCmd ss := by
  match ss with
  | [] => simp only [Block.mapExpr, Block.mapExprM]; rfl
  | s :: rest =>
      simp only [Block.mapExpr, Block.mapExprM]
      rw [Stmt.mapExpr_eq_mapExprM fExpr mapCmd s, Block.mapExpr_eq_mapExprM fExpr mapCmd rest]; rfl
  termination_by sizeOf ss
end

/-- Rewriting a block's expressions and commands rewrites each statement. -/
theorem Block.mapExpr_eq_map (fExpr : P.Expr → P.Expr) (mapCmd : C → C) (ss : Block P C) :
    Block.mapExpr fExpr mapCmd ss = ss.map (Stmt.mapExpr fExpr mapCmd) := by
  induction ss with
  | nil => simp only [Block.mapExpr, List.map_nil]
  | cons s rest ih => simp only [Block.mapExpr, ih, List.map_cons]

/-- Rewriting the expressions and commands of an appended block rewrites both parts. -/
theorem Block.mapExpr_append (fExpr : P.Expr → P.Expr) (mapCmd : C → C) (a b : Block P C) :
    Block.mapExpr fExpr mapCmd (a ++ b) =
      Block.mapExpr fExpr mapCmd a ++ Block.mapExpr fExpr mapCmd b := by
  simp only [Block.mapExpr_eq_map, List.map_append]

mutual
/-- Rewriting a statement's expressions and commands keeps the labels that cover its exits. -/
theorem Stmt.exitsCoveredByBlocks_mapExpr (fExpr : P.Expr → P.Expr) (mapCmd : C → C)
    (labels : List String) (s : Stmt P C) :
    Stmt.exitsCoveredByBlocks labels (Stmt.mapExpr fExpr mapCmd s) ↔
      Stmt.exitsCoveredByBlocks labels s := by
  match s with
  | .cmd c => simp only [Stmt.mapExpr, Stmt.exitsCoveredByBlocks]
  | .block l ss md =>
      simp only [Stmt.mapExpr, Stmt.exitsCoveredByBlocks]
      exact Block.exitsCoveredByBlocks_mapExpr fExpr mapCmd _ ss
  | .ite (.det c) tss ess md =>
      simp only [Stmt.mapExpr, Stmt.exitsCoveredByBlocks]
      rw [Block.exitsCoveredByBlocks_mapExpr fExpr mapCmd labels tss,
        Block.exitsCoveredByBlocks_mapExpr fExpr mapCmd labels ess]
  | .ite .nondet tss ess md =>
      simp only [Stmt.mapExpr, Stmt.exitsCoveredByBlocks]
      rw [Block.exitsCoveredByBlocks_mapExpr fExpr mapCmd labels tss,
        Block.exitsCoveredByBlocks_mapExpr fExpr mapCmd labels ess]
  | .loop (.det g) measure inv body md =>
      simp only [Stmt.mapExpr, Stmt.exitsCoveredByBlocks]
      exact Block.exitsCoveredByBlocks_mapExpr fExpr mapCmd labels body
  | .loop .nondet measure inv body md =>
      simp only [Stmt.mapExpr, Stmt.exitsCoveredByBlocks]
      exact Block.exitsCoveredByBlocks_mapExpr fExpr mapCmd labels body
  | .exit l md => simp only [Stmt.mapExpr, Stmt.exitsCoveredByBlocks]
  termination_by sizeOf s

/-- Rewriting a block's expressions and commands keeps the labels that cover its exits. -/
theorem Block.exitsCoveredByBlocks_mapExpr (fExpr : P.Expr → P.Expr) (mapCmd : C → C)
    (labels : List String) (ss : Block P C) :
    Block.exitsCoveredByBlocks labels (Block.mapExpr fExpr mapCmd ss) ↔
      Block.exitsCoveredByBlocks labels ss := by
  match ss with
  | [] => simp only [Block.mapExpr, Block.exitsCoveredByBlocks]
  | s :: rest =>
      simp only [Block.mapExpr, Block.exitsCoveredByBlocks]
      rw [Stmt.exitsCoveredByBlocks_mapExpr fExpr mapCmd labels s,
        Block.exitsCoveredByBlocks_mapExpr fExpr mapCmd labels rest]
  termination_by sizeOf ss
end

mutual
/-- Every command of a statement whose commands are rewritten by `mapCmd` passes `Q` exactly
    when every command of the statement passes `Q` once rewritten. -/
theorem Stmt.allCmds_mapExpr (Q : C → Bool) (fExpr : P.Expr → P.Expr) (mapCmd : C → C)
    (s : Stmt P C) :
    Stmt.allCmds Q (Stmt.mapExpr fExpr mapCmd s) = Stmt.allCmds (Q ∘ mapCmd) s := by
  match s with
  | .cmd c => simp only [Stmt.mapExpr, Stmt.allCmds, Function.comp]
  | .block l ss md =>
      simp only [Stmt.mapExpr, Stmt.allCmds]
      exact Block.allCmds_mapExpr Q fExpr mapCmd ss
  | .ite (.det c) tss ess md =>
      simp only [Stmt.mapExpr, Stmt.allCmds]
      rw [Block.allCmds_mapExpr Q fExpr mapCmd tss, Block.allCmds_mapExpr Q fExpr mapCmd ess]
  | .ite .nondet tss ess md =>
      simp only [Stmt.mapExpr, Stmt.allCmds]
      rw [Block.allCmds_mapExpr Q fExpr mapCmd tss, Block.allCmds_mapExpr Q fExpr mapCmd ess]
  | .loop (.det g) measure inv body md =>
      simp only [Stmt.mapExpr, Stmt.allCmds]
      exact Block.allCmds_mapExpr Q fExpr mapCmd body
  | .loop .nondet measure inv body md =>
      simp only [Stmt.mapExpr, Stmt.allCmds]
      exact Block.allCmds_mapExpr Q fExpr mapCmd body
  | .exit l md => simp only [Stmt.mapExpr, Stmt.allCmds]
  termination_by sizeOf s

/-- Every command of a block whose commands are rewritten by `mapCmd` passes `Q` exactly when
    every command of the block passes `Q` once rewritten. -/
theorem Block.allCmds_mapExpr (Q : C → Bool) (fExpr : P.Expr → P.Expr) (mapCmd : C → C)
    (ss : Block P C) :
    Block.allCmds Q (Block.mapExpr fExpr mapCmd ss) = Block.allCmds (Q ∘ mapCmd) ss := by
  match ss with
  | [] => simp only [Block.mapExpr, Block.allCmds]
  | s :: rest =>
      simp only [Block.mapExpr, Block.allCmds]
      rw [Stmt.allCmds_mapExpr Q fExpr mapCmd s, Block.allCmds_mapExpr Q fExpr mapCmd rest]
  termination_by sizeOf ss
end

/-! ## `allSubstmts` by constructor -/

/-- `f` holds of every statement of the empty list. -/
theorem Block.allSubstmts_nil (f : Stmt P C → Bool) : Block.allSubstmts f [] = true := by
  simp [Block.allSubstmts]

/-- `f` holds of every statement of a list, nested ones included, exactly when it does of
its head's and of its rest's. -/
theorem Block.allSubstmts_cons (f : Stmt P C → Bool) (s : Stmt P C) (ss : List (Stmt P C)) :
    Block.allSubstmts f (s :: ss) = (Stmt.allSubstmts f s && Block.allSubstmts f ss) := by
  simp [Block.allSubstmts]

/-- At a command, `allSubstmts f` is `f` itself. -/
theorem Stmt.allSubstmts_cmd (f : Stmt P C → Bool) (c : C) :
    Stmt.allSubstmts f (.cmd c) = f (.cmd c) := by
  simp [Stmt.allSubstmts]

/-- At an `exit`, `allSubstmts f` is `f` itself. -/
theorem Stmt.allSubstmts_exit (f : Stmt P C → Bool) (l : String) (md : MetaData P) :
    Stmt.allSubstmts f (.exit l md) = f (.exit l md) := by
  simp [Stmt.allSubstmts]

/-- At a block, `allSubstmts f` asks `f` of the block and of every statement of its
body. -/
theorem Stmt.allSubstmts_block (f : Stmt P C → Bool) (l : String) (ss : List (Stmt P C))
    (md : MetaData P) :
    Stmt.allSubstmts f (.block l ss md) = (f (.block l ss md) && Block.allSubstmts f ss) := by
  simp [Stmt.allSubstmts]

/-- At a conditional, `allSubstmts f` asks `f` of the conditional and of every statement
of both arms. -/
theorem Stmt.allSubstmts_ite (f : Stmt P C → Bool) (g : ExprOrNondet P)
    (tss ess : List (Stmt P C)) (md : MetaData P) :
    Stmt.allSubstmts f (.ite g tss ess md) =
      (f (.ite g tss ess md) && (Block.allSubstmts f tss && Block.allSubstmts f ess)) := by
  simp [Stmt.allSubstmts]

/-- At a loop, `allSubstmts f` asks `f` of the loop and of every statement of its body. -/
theorem Stmt.allSubstmts_loop (f : Stmt P C → Bool) (g : ExprOrNondet P)
    (m : Option P.Expr) (invs : List (String × P.Expr)) (body : List (Stmt P C))
    (md : MetaData P) :
    Stmt.allSubstmts f (.loop g m invs body md) =
      (f (.loop g m invs body md) && Block.allSubstmts f body) := by
  simp [Stmt.allSubstmts]

/-- A statement passing `Stmt.allSubstmts f` passes `f`. -/
theorem Stmt.allSubstmts_self {f : Stmt P C → Bool} {s : Stmt P C}
    (h : Stmt.allSubstmts f s = true) : f s = true := by
  cases s with
  | cmd c => rwa [Stmt.allSubstmts_cmd] at h
  | block l ss md => rw [Stmt.allSubstmts_block, Bool.and_eq_true] at h; exact h.1
  | ite g t e md => rw [Stmt.allSubstmts_ite, Bool.and_eq_true] at h; exact h.1
  | loop g m i b md => rw [Stmt.allSubstmts_loop, Bool.and_eq_true] at h; exact h.1
  | exit l md => rwa [Stmt.allSubstmts_exit] at h

/-! ## `noLoops` by constructor -/

/-- The `exit` targets of a concatenation are those of its parts. -/
theorem Block.labels_append (a b : List (Stmt P C)) :
    Block.labels (a ++ b) = Block.labels a ++ Block.labels b := by
  induction a with
  | nil => rfl
  | cons s rest ih => simp only [List.cons_append, Block.labels, ih, List.append_assoc]

/-- A list of command statements has no `exit` target. -/
theorem Block.labels_map_cmd {α : Type} (f : α → C) (cs : List α) :
    Block.labels (cs.map fun a => Stmt.cmd (P := P) (f a)) = [] := by
  induction cs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, Block.labels, Stmt.labels, ih, List.append_nil]

/-- Mapping the expressions and commands of a list keeps its `exit` targets. -/
theorem Block.labels_mapExpr (fe : P.Expr → P.Expr) (fc : C → C) (ss : List (Stmt P C)) :
    Block.labels (Block.mapExpr fe fc ss) = Block.labels ss := by
  induction ss using Block.mapExpr.induct (motive1 := fun s =>
      Stmt.labels (Stmt.mapExpr fe fc s) = Stmt.labels s) <;>
    simp_all only [Stmt.mapExpr, Block.mapExpr, Stmt.labels, Block.labels]

/-- A list of command statements has no loop measure. -/
theorem Block.measures_map_cmd {α : Type} (f : α → C) (cs : List α) :
    Block.measures (cs.map fun a => Stmt.cmd (P := P) (f a)) = [] := by
  induction cs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, Block.measures, Stmt.measures, ih, List.append_nil]

/-- The empty list has no loops. -/
theorem Block.noLoops_nil : Block.noLoops ([] : List (Stmt P C)) = true := by
  simp [Block.noLoops, Block.allSubstmts]

/-- A list has no loops exactly when its head and its rest have none. -/
theorem Block.noLoops_cons (s : Stmt P C) (ss : List (Stmt P C)) :
    Block.noLoops (s :: ss) = (Stmt.noLoops s && Block.noLoops ss) := by
  simp [Block.noLoops, Stmt.noLoops, Block.allSubstmts]

/-- A command has no loops. -/
theorem Stmt.noLoops_cmd (c : C) : Stmt.noLoops (.cmd c : Stmt P C) = true := by
  simp [Stmt.noLoops, Stmt.allSubstmts, Stmt.isNotLoop]

/-- An `ite` has no loops exactly when its two branches have none. -/
theorem Stmt.noLoops_ite (g : ExprOrNondet P) (tss ess : List (Stmt P C)) (md : MetaData P) :
    Stmt.noLoops (.ite g tss ess md) = (Block.noLoops tss && Block.noLoops ess) := by
  simp [Stmt.noLoops, Block.noLoops, Stmt.allSubstmts, Stmt.isNotLoop]

/-- A block has no loops exactly when its body has none. -/
theorem Stmt.noLoops_block (l : String) (ss : List (Stmt P C)) (md : MetaData P) :
    Stmt.noLoops (.block l ss md) = Block.noLoops ss := by
  simp [Stmt.noLoops, Block.noLoops, Stmt.allSubstmts, Stmt.isNotLoop]

/-- A loop is not loop-free. -/
theorem Stmt.noLoops_loop (g : ExprOrNondet P) (m : Option P.Expr) (inv : List (String × P.Expr))
    (body : List (Stmt P C)) (md : MetaData P) :
    Stmt.noLoops (.loop g m inv body md) = false := by
  simp [Stmt.noLoops, Stmt.allSubstmts, Stmt.isNotLoop]

/-- An `exit` has no loops. -/
theorem Stmt.noLoops_exit (l : String) (md : MetaData P) :
    Stmt.noLoops (.exit l md : Stmt P C) = true := by
  simp [Stmt.noLoops, Stmt.allSubstmts, Stmt.isNotLoop]

/-! ## Tree form -/

/-- A list in tree form satisfies `Block.allSubstmts f` for every `f` holding of every command
    and of every `ite *`. -/
theorem Block.treeForm_allSubstmts {f : Stmt P (CmdExt P) → Bool}
    (hc : ∀ c : Cmd P, f (.cmd (.cmd c)) = true) (hi : ∀ t e md, f (.ite .nondet t e md) = true) :
    ∀ {ss : Block P (CmdExt P)}, Block.treeForm ss = true → Block.allSubstmts f ss = true := by
  intro ss h
  induction ss using Block.treeForm.induct <;>
    simp_all [Block.treeForm, Block.allSubstmts, Stmt.allSubstmts]

/-- A list in tree form has no `exit`. -/
theorem Block.labels_of_treeForm :
    ∀ {ss : Block P (CmdExt P)}, Block.treeForm ss = true → Block.labels ss = [] := by
  intro ss h
  induction ss using Block.treeForm.induct <;>
    simp_all [Block.treeForm, Block.labels, Stmt.labels]

/-- A list in tree form has no loop measure. -/
theorem Block.measures_of_treeForm :
    ∀ {ss : Block P (CmdExt P)}, Block.treeForm ss = true → Block.measures ss = [] := by
  intro ss h
  induction ss using Block.treeForm.induct <;>
    simp_all [Block.treeForm, Block.measures, Stmt.measures]

/-! ## Checks after assertions -/

/-- A check is an `assert`, a `check` or a `cover` command. -/
private theorem Stmt.isCheck_eq_true_iff {s : Stmt P (CmdExt P)} :
    s.isCheck = true ↔ (∃ l b md, s = .cmd (.cmd (.assert l b md))) ∨
      (∃ l b md, s = .cmd (.cmd (.check l b md))) ∨
      (∃ l b md, s = .cmd (.cmd (.cover l b md))) := by
  rcases s with (c | _) | _ | _ | _ | _
  · cases c <;> simp [Stmt.isCheck]
  all_goals simp [Stmt.isCheck]

/-- A list of checks has only checks after each `assert`. -/
theorem Block.onlyChecksAfterAssert_of_all_isCheck {cs : Block P (CmdExt P)}
    (h : cs.all Stmt.isCheck = true) : Block.onlyChecksAfterAssert cs = true := by
  fun_induction Block.onlyChecksAfterAssert cs <;> grind [Stmt.isCheck, Stmt.isCheck_eq_true_iff]

/-- A list of checks is in tree form. -/
theorem Block.treeForm_of_all_isCheck {cs : Block P (CmdExt P)}
    (h : cs.all Stmt.isCheck = true) : Block.treeForm cs = true := by
  fun_induction Block.treeForm cs <;> grind [Stmt.isCheck, Stmt.isCheck_eq_true_iff]

/-! ## Checks of a concatenation -/

/-- An obligation of a concatenation is one of its parts. -/
theorem Block.hasCheck_append (a b : Block P (CmdExt P)) :
    Block.hasCheck (a ++ b) = (Block.hasCheck a || Block.hasCheck b) := by
  induction a <;> simp_all [Block.hasCheck, Bool.or_assoc]

/-- The arms of the `ite`s of a concatenation are those of its parts. -/
theorem Block.armsHaveChecks_append (a b : Block P (CmdExt P)) :
    Block.armsHaveChecks (a ++ b) = (Block.armsHaveChecks a && Block.armsHaveChecks b) := by
  induction a <;> simp_all [Block.armsHaveChecks, Bool.and_assoc]

/-- A passive list has no block or exit labels. -/
theorem Block.labels_of_passiveForm {ss : Block P (CmdExt P)} (h : Block.passiveForm ss = true) :
    Block.labels ss = [] := by
  induction ss using Block.passiveForm.induct <;>
    simp_all [Block.passiveForm, Block.labels, Stmt.labels]

/-- A list in passive form has no loop measure. -/
theorem Block.measures_of_passiveForm {ss : Block P (CmdExt P)}
    (h : Block.passiveForm ss = true) : Block.measures ss = [] := by
  induction ss using Block.passiveForm.induct <;>
    simp_all [Block.passiveForm, Block.measures, Stmt.measures]

/-! ## Def-use well-formedness of passive lists in tree form -/

section DefUseCmdExt
variable [HasFvar P] [HasFvars P] [HasOps P] [DecidableEq P.Ident]

/-- A passive statement list in tree form that reads only names defined before it from the names
    `D` (`Block.readsDefined D`) is def-use well formed from the defined-names predicate of `D`
    when its operators are declared; it modifies no name, its top-level definitions are among its
    definitions, and it reads only names of `D` or names it defines. -/
theorem Block.defUseWellFormed_of_readsDefined {df : P.Ident → Bool} (ss : Block P (CmdExt P)) :
    ∀ {D : List P.Ident} {dv : P.Ident → Bool}, Block.readsDefined D ss = true →
    Block.treeForm ss = true → Block.passiveForm ss = true → (∀ n, dv n = true ↔ n ∈ D) →
    (∀ o ∈ Block.getOps ss, df o = true) →
    Block.defUseWellFormed dv df ss = true ∧ Block.modifiedVars ss = [] ∧
      (∀ n ∈ Block.definedVars ss true, n ∈ Block.definedVars ss false) ∧
      ∀ n ∈ Block.getVars ss, n ∈ D ∨ n ∈ Block.definedVars ss false := by
  induction ss using Block.passiveForm.induct
  case case1 => simp [Block.defUseWellFormed, Block.getVars]
  case case2 x ty e md rest ih =>
    intro D dv hr hT hP hd ho
    have hd' : ∀ n, (dv n || decide (n ∈ [x])) = true ↔ n ∈ x :: D := by simp [hd, or_comm]
    rcases e with e | _ <;>
      simp only [Block.readsDefined, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
        List.contains_iff_mem] at hr
    all_goals
      obtain ⟨i1, i2, i3, i4⟩ := ih hr.2 (by simpa [Block.treeForm] using hT)
        (by simpa [Block.passiveForm] using hP) hd' fun o h => ho o (by simp [Block.getOps, h])
      simp only [Block.getOps, Stmt.getOps, HasOpsImp.getOps, CmdExt.getOps, Cmd.getOps,
        List.mem_append] at ho
      simp only [Block.defUseWellFormed, Stmt.defUseWellFormed, Stmt.definedVars,
        HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars, ExprOrNondet.getVars,
        HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars, HasVarsImp.definedVars,
        CmdExt.definedVars, Cmd.definedVars, HasOpsImp.getOps, CmdExt.getOps, Cmd.getOps,
        Block.modifiedVars, Stmt.modifiedVars, Block.definedVars, Block.getVars, Stmt.getVars, i2]
      refine ⟨by simp_all, rfl, fun n hn => by grind, fun n hn => by grind⟩
  case case3 l e md rest ih | case4 l e md rest ih | case5 l e md rest ih
  | case7 l e md rest ih =>
    intro D dv hr hT hP hd ho
    simp only [Block.readsDefined, Bool.and_eq_true, List.all_eq_true,
      List.contains_iff_mem] at hr
    simp only [Block.getOps, Stmt.getOps, HasOpsImp.getOps, CmdExt.getOps, Cmd.getOps,
      List.mem_append] at ho
    obtain ⟨i1, i2, i3, i4⟩ := ih hr.2 (by simpa [Block.treeForm] using hT)
      (by simpa [Block.passiveForm] using hP) (dv := fun n => dv n || decide (n ∈ []))
      (by simp [hd]) fun o h => ho o (.inr h)
    simp only [Block.defUseWellFormed, Stmt.defUseWellFormed, Stmt.definedVars,
      HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars, HasVarsImp.modifiedVars,
      CmdExt.modifiedVars, Cmd.modifiedVars, HasVarsImp.definedVars, CmdExt.definedVars,
      Cmd.definedVars, HasOpsImp.getOps, CmdExt.getOps, Cmd.getOps, Block.modifiedVars,
      Stmt.modifiedVars, Block.definedVars, Block.getVars, Stmt.getVars, i2]
    refine ⟨by simp_all, rfl, fun n hn => by grind, fun n hn => by grind⟩
  case case6 t e md rest ihT ihE _ =>
    intro D dv hr hT hP hd ho
    simp only [Block.treeForm, List.isEmpty_iff, Bool.and_eq_true] at hT
    obtain ⟨⟨rfl, hT1⟩, hT2⟩ := hT
    simp only [Block.passiveForm, Bool.and_eq_true] at hP
    simp only [Block.readsDefined, Bool.and_eq_true] at hr
    simp only [Block.getOps, Stmt.getOps, ExprOrNondet.getOps, List.nil_append,
      List.append_nil, List.mem_append] at ho
    obtain ⟨t1, t2, t3, t4⟩ := ihT hr.1 hT1 hP.1.1 hd fun o h => ho o (.inl h)
    obtain ⟨e1, e2, e3, e4⟩ := ihE hr.2 hT2 hP.1.2 hd fun o h => ho o (.inr h)
    simp only [Block.defUseWellFormed, Stmt.defUseWellFormed, ExprOrNondet.getVars,
      ExprOrNondet.getOps, Block.modifiedVars, Stmt.modifiedVars, Block.definedVars,
      Stmt.definedVars, Block.getVars, Stmt.getVars, t1, e1, t2, e2]
    refine ⟨by simp, by simp, fun n hn => by simp at hn, fun n hn => by grind⟩
  case case8 =>
    intro D dv hr hT hP
    simp_all [Block.passiveForm]

/-- The operators of a def-use well-formed list in tree form are declared. -/
theorem Block.getOps_declared_of_defUseWellFormed {df : P.Ident → Bool} (ss : Block P (CmdExt P)) :
    ∀ {dv : P.Ident → Bool}, Block.treeForm ss = true →
    Block.defUseWellFormed dv df ss = true → ∀ o ∈ Block.getOps ss, df o = true := by
  induction ss using Block.treeForm.induct
  case case1 => simp [Block.getOps]
  case case7 t e md rest ihT ihE =>
    intro dv hT hd o ho
    simp only [Block.treeForm, List.isEmpty_iff, Bool.and_eq_true] at hT
    obtain ⟨⟨rfl, hT1⟩, hT2⟩ := hT
    simp only [Block.defUseWellFormed, Stmt.defUseWellFormed, ExprOrNondet.getVars,
      ExprOrNondet.getOps, List.all_nil, Bool.true_and, Bool.and_eq_true] at hd
    simp only [Block.getOps, Stmt.getOps, ExprOrNondet.getOps, List.nil_append, List.append_nil,
      List.mem_append] at ho
    exact ho.elim (ihT hT1 hd.1.1 o) (ihE hT2 hd.1.2 o)
  case case9 => intro dv hT; simp_all [Block.treeForm]
  all_goals
    rename_i ih
    intro dv hT hd o ho
    simp only [Block.defUseWellFormed, Bool.and_eq_true] at hd
    simp only [Block.getOps, List.mem_append] at ho
    refine ho.elim (fun ho => ?_) (ih (by simpa [Block.treeForm] using hT) hd.2 o)
    simp only [Stmt.getOps, Stmt.defUseWellFormed, Bool.and_eq_true, List.all_eq_true] at ho hd
    exact hd.1.2 o ho

omit [HasOps P] [DecidableEq P.Ident] in
mutual
/-- Every variable a statement defines occurs in it. -/
theorem Stmt.definedVars_subset_idents :
    ∀ (s : Stmt P (CmdExt P)) (b : Bool), ∀ x ∈ Stmt.definedVars s b, x ∈ Stmt.idents s
  | .cmd (.cmd (.init y _ e _)), _, x, hx => by
    cases e <;> simp_all [HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars,
      Stmt.idents]
  | .cmd (.cmd (.set _ _ _)), _, x, hx | .cmd (.cmd (.assert _ _ _)), _, x, hx
  | .cmd (.cmd (.assume _ _ _)), _, x, hx | .cmd (.cmd (.cover _ _ _)), _, x, hx
  | .cmd (.call _ _ _ _), _, x, hx => by
    simp [HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars] at hx
  | .block _ bss _, b, x, hx => by
    cases b <;> simp only [Stmt.definedVars, Bool.false_eq_true, ite_false, ite_true,
      List.not_mem_nil] at hx
    exact Block.definedVars_subset_idents bss _ x hx
  | .ite _ tss ess _, b, x, hx => by
    cases b <;> simp only [Stmt.definedVars, Bool.false_eq_true, ite_false, ite_true,
      List.not_mem_nil, List.mem_append] at hx
    simp only [Stmt.idents, List.mem_append]
    rcases hx with hx | hx
    · exact .inl (.inr (Block.definedVars_subset_idents tss _ x hx))
    · exact .inr (Block.definedVars_subset_idents ess _ x hx)
  | .loop _ _ _ body _, b, x, hx => by
    cases b <;> simp only [Stmt.definedVars, Bool.false_eq_true, ite_false, ite_true,
      List.not_mem_nil] at hx
    simp only [Stmt.idents, List.mem_append]
    exact .inr (Block.definedVars_subset_idents body _ x hx)
  | .exit _ _, _, x, hx => by simp at hx

/-- Every variable a statement list defines occurs in it. -/
theorem Block.definedVars_subset_idents :
    ∀ (ss : List (Stmt P (CmdExt P))) (b : Bool), ∀ x ∈ Block.definedVars ss b, x ∈ Block.idents ss
  | [], _, x, hx => by simp at hx
  | s :: rest, b, x, hx => by
    simp only [Block.definedVars, List.mem_append] at hx
    simp only [Block.idents, List.mem_append]
    exact hx.imp (Stmt.definedVars_subset_idents s b x) (Block.definedVars_subset_idents rest b x)
end

omit [HasOps P] [DecidableEq P.Ident] in
mutual
/-- Every variable occurring in a statement is one it reads, modifies or defines. -/
theorem Stmt.idents_subset_vars :
    ∀ (s : Stmt P (CmdExt P)), ∀ x ∈ Stmt.idents s,
      x ∈ Stmt.getVars s ∨ x ∈ Stmt.modifiedVars s ∨ x ∈ Stmt.definedVars s false
  | .cmd (.cmd (.init y _ e _)), x, hx => by
    cases e <;> simp only [Stmt.idents, List.mem_cons] at hx <;>
      simp only [Stmt.getVars, Stmt.modifiedVars, Stmt.definedVars, HasVarsImp.readVars,
        HasVarsImp.modifiedVars, HasVarsImp.definedVars, CmdExt.readVars, CmdExt.modifiedVars,
        CmdExt.definedVars, Cmd.getVars, Cmd.modifiedVars, Cmd.definedVars,
        ExprOrNondet.getVars, List.mem_singleton, List.not_mem_nil, false_or] <;>
      rcases hx with h | h <;> simp_all
  | .cmd (.cmd (.set y e _)), x, hx => by
    cases e <;> simp only [Stmt.idents, List.mem_append] at hx <;>
      simp only [Stmt.getVars, Stmt.modifiedVars, Stmt.definedVars, HasVarsImp.readVars,
        HasVarsImp.modifiedVars, HasVarsImp.definedVars, CmdExt.readVars, CmdExt.modifiedVars,
        CmdExt.definedVars, Cmd.getVars, Cmd.modifiedVars, Cmd.definedVars,
        ExprOrNondet.getVars, List.not_mem_nil, or_false] <;>
      (simp only [PureExpr.locVars, PureExpr.locUses,
        List.mem_append] at hx ⊢ <;> grind)
  | .cmd (.cmd (.assert _ _ _)), x, hx | .cmd (.cmd (.check _ _ _)), x, hx
  | .cmd (.cmd (.assume _ _ _)), x, hx
  | .cmd (.cmd (.cover _ _ _)), x, hx => by
    simp_all [Stmt.idents, Stmt.getVars, HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars]
  | .cmd (.call _ _ args _), x, hx => by
    simp only [Stmt.idents, List.mem_append, List.mem_flatMap] at hx
    simp only [Stmt.getVars, Stmt.modifiedVars, HasVarsImp.readVars, CmdExt.readVars,
      HasVarsImp.modifiedVars, CmdExt.modifiedVars, List.mem_flatMap]
    rcases hx with ⟨e, he, hx⟩ | hx
    · refine .inl ⟨e, ?_, hx⟩
      simp only [CallArg.getInArgs, List.mem_filterMap] at he
      obtain ⟨a, ha, hae⟩ := he
      simp only [Calls.getInputExprs, List.mem_filterMap]
      exact ⟨a, ha, by cases a <;> simp_all⟩
    · exact .inr (.inl hx)
  | .block _ bss _, x, hx => by
    simpa [Stmt.getVars, Stmt.modifiedVars, Stmt.definedVars, Stmt.idents] using
      Block.idents_subset_vars bss x hx
  | .ite c tss ess _, x, hx => by
    simp only [Stmt.idents, List.mem_append] at hx
    simp only [Stmt.getVars, Stmt.modifiedVars, Stmt.definedVars, Bool.false_eq_true,
      ite_false, List.mem_append]
    rcases hx with (hx | hx) | hx
    · exact .inl (.inl (.inl hx))
    · rcases Block.idents_subset_vars tss x hx with h | h | h
      · exact .inl (.inl (.inr h))
      · exact .inr (.inl (.inl h))
      · exact .inr (.inr (.inl h))
    · rcases Block.idents_subset_vars ess x hx with h | h | h
      · exact .inl (.inr h)
      · exact .inr (.inl (.inr h))
      · exact .inr (.inr (.inr h))
  | .loop g m inv body _, x, hx => by
    simp only [Stmt.idents, List.mem_append] at hx
    simp only [Stmt.getVars, Stmt.modifiedVars, Stmt.definedVars, Bool.false_eq_true,
      ite_false, List.mem_append]
    rcases hx with ((hx | hx) | hx) | hx
    · exact .inl (.inl (.inl (.inl hx)))
    · exact .inl (.inl (.inl (.inr hx)))
    · exact .inl (.inl (.inr hx))
    · exact (Block.idents_subset_vars body x hx).imp_left .inr
  | .exit _ _, x, hx => by simp [Stmt.idents] at hx

/-- Every variable occurring in a statement list is one it reads, modifies or defines. -/
theorem Block.idents_subset_vars :
    ∀ (ss : List (Stmt P (CmdExt P))), ∀ x ∈ Block.idents ss,
      x ∈ Block.getVars ss ∨ x ∈ Block.modifiedVars ss ∨ x ∈ Block.definedVars ss false
  | [], x, hx => by simp [Block.idents] at hx
  | s :: rest, x, hx => by
    simp only [Block.idents, List.mem_append] at hx
    simp only [Block.getVars, Block.modifiedVars, Block.definedVars, List.mem_append]
    rcases hx with hx | hx
    · rcases Stmt.idents_subset_vars s x hx with h | h | h
      · exact .inl (.inl h)
      · exact .inr (.inl (.inl h))
      · exact .inr (.inr (.inl h))
    · rcases Block.idents_subset_vars rest x hx with h | h | h
      · exact .inl (.inr h)
      · exact .inr (.inl (.inr h))
      · exact .inr (.inr (.inr h))
end

end DefUseCmdExt

/-! ## Free, assigned and checked variables

The linear implementations compute the analyses they implement (`Block.freeVarsH_eq`,
`Block.assignedVarsH_eq`), and `exprFV e` holds exactly the free variables of `e`
(`mem_exprFV`). -/

section FreeVars

variable [BEq P.Ident] [LawfulBEq P.Ident] [Hashable P.Ident] [HasFvars P]

omit [BEq P.Ident] [LawfulBEq P.Ident] [Hashable P.Ident] [HasFvars P] in
/-- `Block.assignedVarsH` computes `Block.assignedVars`, linearly where the nested appends of
    `Block.assignedVars` copy the variables of a statement once per enclosing level. -/
theorem Block.assignedVarsH_eq (ss : Block P (CmdExt P)) :
    Block.assignedVarsH ss = Block.assignedVars ss := by
  have h : ∀ acc, Block.assignedVarsAcc ss acc = Block.assignedVars ss ++ acc := by
    intro acc
    induction ss, acc using Block.assignedVarsAcc.induct
      (motive_2 := fun s acc => Stmt.assignedVarsAcc s acc = Stmt.assignedVars s ++ acc) <;>
      simp_all [Block.assignedVarsAcc, Stmt.assignedVarsAcc, Block.assignedVars, Stmt.assignedVars]
  simpa [Block.assignedVarsH] using h []

omit [LawfulBEq P.Ident] [HasFvars P] in
/-- `ScopeCount.emitFree b xs acc` prepends, reversed, the variables of `xs` not declared in `b`. -/
private theorem ScopeCount.emitFree_eq (b : ScopeCount P) : ∀ (xs acc : List P.Ident),
    ScopeCount.emitFree b xs acc = (xs.filter fun x => !b.contains x).reverse ++ acc := by
  intro xs
  induction xs <;> intro acc <;> grind [ScopeCount.emitFree]

omit [HasFvars P] in
/-- A scope hash map holds the names of the scope list it represents. -/
theorem ScopeCountRep.contains_eq {b : ScopeCount P} {T : List P.Ident} (h : ScopeCountRep b T) :
    b.contains = T.contains := by
  funext x
  rw [Std.HashMap.contains_eq_isSome_getElem?, h x]
  split <;> simp_all [List.count_eq_zero]

omit [HasFvars P] in
/-- Declaring `x` adds `x` to the represented scope list. -/
theorem ScopeCountRep.inc {b : ScopeCount P} {T : List P.Ident} (h : ScopeCountRep b T)
    (x : P.Ident) :
    ScopeCountRep (b.inc x) (x :: T) :=
  fun y => by grind [ScopeCountRep, ScopeCount.inc, Std.HashMap.getD_eq_getD_getElem?]

omit [HasFvars P] in
/-- Leaving the scopes of the names `d` removes them from the represented scope list. -/
theorem ScopeCountRep.decs {d T : List P.Ident} :
    ∀ {b : ScopeCount P}, ScopeCountRep b (d ++ T) →
      ScopeCountRep (d.foldl ScopeCount.dec b) T := by
  induction d with
  | nil => exact id
  | cons x d ih =>
    refine fun h => ih fun y => ?_
    cases hc : (d ++ T).count x <;> grind [h x, h y, ScopeCount.dec]

/-- The walks `Block.freeVarsWalk`, `Block.freeVarsGo`, `Stmt.freeVarsWalk` on a scope hash map
    representing the scope list `T` prepend, reversed, the free variables not in `T`;
    `Block.freeVarsGo` also prepends the declarations `d`
    of the list to `added`, its map representing `d ++ T`, and the other maps represent `T`. -/
private theorem freeVars_walk_spec :
    (∀ b acc (ss : Block P (CmdExt P)), ∀ T, ScopeCountRep b T → (Block.freeVarsWalk b acc ss).2 =
        ((Block.freeVars ss).filter fun x => !T.contains x).reverse ++ acc ∧
      ScopeCountRep (Block.freeVarsWalk b acc ss).1 T) ∧
    (∀ b acc added (ss : Block P (CmdExt P)), ∀ T, ScopeCountRep b T →
      (Block.freeVarsGo b acc added ss).2.1 =
        ((Block.freeVars ss).filter fun x => !T.contains x).reverse ++ acc ∧
      ∃ d, (Block.freeVarsGo b acc added ss).2.2 = d ++ added ∧
        ScopeCountRep (Block.freeVarsGo b acc added ss).1 (d ++ T)) ∧
    (∀ b acc (s : Stmt P (CmdExt P)), ∀ T, ScopeCountRep b T → (Stmt.freeVarsWalk b acc s).2 =
        ((Stmt.freeVars s).filter fun x => !T.contains x).reverse ++ acc ∧
      ScopeCountRep (Stmt.freeVarsWalk b acc s).1 T) := by
  apply Block.freeVarsWalk.mutual_induct (P := P)
  case case2 => exact fun _ _ _ T h =>
    ⟨by simp [Block.freeVarsGo, Block.freeVars], [], by simp [Block.freeVarsGo, h]⟩
  case case3 =>
    intro b acc added x ty e md rest acc1 ih T h
    obtain ⟨h1, d, h2, h3⟩ := ih _ (h.inc x)
    rw [Block.freeVarsGo.eq_def]
    refine ⟨h1.trans ?_, d ++ [x], h2.trans (List.append_cons ..), List.append_cons d x T ▸ h3⟩
    cases e <;>
      simp [acc1, Block.freeVars, ScopeCount.emitFree_eq, h.contains_eq, Bool.and_comm, bne,
        Bool.beq_eq_decide_eq]
  all_goals intros
  all_goals grind [Block.freeVarsWalk, Block.freeVarsGo, Stmt.freeVarsWalk, Block.freeVars,
    Stmt.freeVars, ScopeCount.emitFree_eq, ScopeCountRep.contains_eq, ScopeCountRep.inc,
    ScopeCountRep.decs]

/-- `Block.freeVarsH` computes `Block.freeVars`, linearly where `Block.freeVars` filters the free
    variables of the rest of a list at each `init`. -/
theorem Block.freeVarsH_eq (ss : Block P (CmdExt P)) : Block.freeVarsH ss = Block.freeVars ss :=
  by simp [Block.freeVarsH, (freeVars_walk_spec.1 {} [] ss [] fun _ => by simp).1]

/-- The deduplicated free variables `exprFV e` are the free variables of `e`. -/
theorem mem_exprFV {e : P.Expr} {x : P.Ident} :
    x ∈ exprFV e ↔ x ∈ HasFvars.getFvars e := Strata.Util.OrderedSet.mem_eraseDups

/-- A free variable of `e` is a deduplicated free variable of `e` (`mem_exprFV` reversed, the
    form in which the free variables of the identifier lists `Block.idents` meet `exprFV`). -/
theorem getFvars_mem_exprFV {e : P.Expr} {x : P.Ident} :
    x ∈ HasFvars.getFvars e ↔ x ∈ exprFV e := mem_exprFV.symm

mutual
/-- Every free variable of a statement is one of its identifiers. -/
theorem Stmt.mem_idents_of_mem_freeVars :
    ∀ (s : Stmt P (CmdExt P)) {x : P.Ident}, x ∈ Stmt.freeVars s → x ∈ Stmt.idents s
  | .cmd (.cmd (.init _ _ (.det _) _)), _, h
  | .cmd (.cmd (.set _ (.det _) _)), _, h
  | .cmd (.cmd (.assume _ _ _)), _, h | .cmd (.cmd (.assert _ _ _)), _, h
  | .cmd (.cmd (.check _ _ _)), _, h
  | .cmd (.cmd (.cover _ _ _)), _, h => by
    simp only [Stmt.freeVars, Stmt.idents, List.mem_cons, List.mem_append, mem_exprFV] at h ⊢
    first | exact h | exact .inr h
  | .cmd (.cmd (.init _ _ .nondet _)), _, h | .cmd (.call _ _ _ _), _, h
  | .exit _ _, _, h => by simp [Stmt.freeVars] at h
  | .cmd (.cmd (.set _ .nondet _)), _, h => by simpa [Stmt.freeVars, Stmt.idents] using h
  | .block _ ss _, _, h => Block.mem_idents_of_mem_freeVars ss h
  | .ite c tss ess _, _, h => by
    simp only [Stmt.freeVars, Stmt.idents, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · cases c <;> simp_all [mem_exprFV, ExprOrNondet.getVars]
    · exact .inl (.inr (Block.mem_idents_of_mem_freeVars tss h))
    · exact .inr (Block.mem_idents_of_mem_freeVars ess h)
  | .loop _ _ _ body _, _, h => by
    simp only [Stmt.freeVars, Stmt.idents, List.mem_append] at h ⊢
    exact .inr (Block.mem_idents_of_mem_freeVars body h)

/-- Every free variable of a statement list is one of its identifiers. -/
theorem Block.mem_idents_of_mem_freeVars :
    ∀ (ss : Block P (CmdExt P)) {x : P.Ident}, x ∈ Block.freeVars ss → x ∈ Block.idents ss
  | [], _, h => by simp [Block.freeVars] at h
  | s :: rest, x, h => by
    match s with
    | .cmd (.cmd (.init y _ e _)) =>
      simp only [Block.freeVars, List.mem_append, List.mem_filter] at h
      simp only [Block.idents, List.mem_append]
      rcases h with h | ⟨h, -⟩
      · cases e <;> simp_all [Stmt.idents, mem_exprFV]
      · exact .inr (Block.mem_idents_of_mem_freeVars rest h)
    | .cmd (.cmd (.set ..)) | .cmd (.cmd (.assume ..)) | .cmd (.cmd (.assert ..))
    | .cmd (.cmd (.check ..))
    | .cmd (.cmd (.cover ..)) | .cmd (.call ..) | .block .. | .ite .. | .loop ..
    | .exit .. =>
      simp only [Block.freeVars, List.mem_append] at h
      simp only [Block.idents, List.mem_append]
      rcases h with h | h
      · exact .inl (Stmt.mem_idents_of_mem_freeVars _ h)
      · exact .inr (Block.mem_idents_of_mem_freeVars rest h)
end

end FreeVars

/-! ## Well-scopedness of loop-free statement lists

A list that passes the Boolean check `Block.wellScopedB` is well scoped
(`Block.wellScoped_of_wellScopedB`), and the one-pass hash-set check `Block.wellScopedH`
computes `Block.wellScopedB` (`Block.wellScopedH_eq`). -/

section WellScoped

/-- A statement list that passes the well-scopedness check `Block.wellScopedB` is well scoped
    (`Block.WellScoped`). -/
theorem Block.wellScoped_of_wellScopedB [BEq P.Ident] [HasFvars P] [LawfulBEq P.Ident]
    [Hashable P.Ident] {Lc : List P.Ident} :
    ∀ {S : List P.Ident} {ss : Block P (CmdExt P)},
      Block.wellScopedB Lc S ss = true → Block.WellScoped Lc S ss := by
  intro S ss h
  induction S, ss using Block.wellScopedB.induct
    (motive_2 := fun S s => Stmt.wellScopedB Lc S s = true → Stmt.WellScoped Lc S s) <;>
    grind [Block.wellScopedB, Stmt.wellScopedB, Block.WellScoped, Stmt.WellScoped]

variable [DecidableEq P.Ident] [BEq P.Ident] [LawfulBEq P.Ident] [Hashable P.Ident]

omit [DecidableEq P.Ident] in
/-- Declaring the names of `S` in order represents `S`. -/
private theorem ScopeCountRep.ofList (S : List P.Ident) :
    ScopeCountRep (S.foldl ScopeCount.inc {}) S := by
  suffices h : ∀ T (b : ScopeCount P), ScopeCountRep b T →
      ScopeCountRep (S.foldl ScopeCount.inc b) (S.reverse ++ T) by
    simpa [ScopeCountRep] using h [] {} fun x => by simp
  induction S <;> grind [ScopeCountRep.inc]

variable [HasFvars P]

/-- The hash-set walks agree with the Boolean checks on a scope hash map representing the scope
    list `T`: `Block.wellScopedHWalk`, `Block.wellScopedHGo`, `Stmt.wellScopedHWalk` succeed
    exactly when `Block.wellScopedB`, `Block.wellScopedB`, `Stmt.wellScopedB` hold, and their
    results represent the scope list after the walk. -/
private theorem Block.wellScopedHWalk_spec (Lc : List P.Ident) (lc : Std.HashSet P.Ident)
    (hlc : ∀ x, lc.contains x = Lc.contains x) :
    (∀ b ss, ∀ T, ScopeCountRep b T →
      (Block.wellScopedHWalk lc b ss).isSome = Block.wellScopedB Lc T ss ∧
      ∀ b', Block.wellScopedHWalk lc b ss = some b' → ScopeCountRep b' T) ∧
    (∀ b a ss, ∀ T, ScopeCountRep b T →
      (Block.wellScopedHGo lc b a ss).isSome = Block.wellScopedB Lc T ss ∧
      ∀ b' a', Block.wellScopedHGo lc b a ss = some (b', a') →
        ∃ d, a' = d ++ a ∧ ScopeCountRep b' (d ++ T)) ∧
    (∀ b s, ∀ T, ScopeCountRep b T → (∀ x ty e md, s = .cmd (.cmd (.init x ty e md)) → False) →
      (Stmt.wellScopedHWalk lc b s).isSome = Stmt.wellScopedB Lc T s ∧
        ∀ b', Stmt.wellScopedHWalk lc b s = some b' → ScopeCountRep b' T) := by
  apply Block.wellScopedHWalk.mutual_induct lc <;> intros
  all_goals try grind [‹ScopeCountRep _ _›.contains_eq, Block.wellScopedHWalk,
    Block.wellScopedHGo, Stmt.wellScopedHWalk, Block.wellScopedB, Stmt.wellScopedB,
    Stmt.topInits, ScopeCountRep.decs, ScopeCountRep.inc]
  all_goals simp_all [Block.wellScopedHGo, Stmt.wellScopedHWalk, Block.wellScopedB,
    Stmt.wellScopedB]

/-- `Block.wellScopedH` computes `Block.wellScopedB`, linearly where `Block.wellScopedB` looks
    names up in the scope and locals lists. -/
theorem Block.wellScopedH_eq (Lc S : List P.Ident) (ss : Block P (CmdExt P)) :
    Block.wellScopedH Lc S ss = Block.wellScopedB Lc S ss :=
  ((Block.wellScopedHWalk_spec Lc _ fun _ => Std.HashSet.contains_ofList).1 _ ss S
    (ScopeCountRep.ofList S)).1

end WellScoped

mutual
/-- A loop-free statement has no measure. -/
theorem Stmt.measures_nil_of_noLoops (s : Stmt P C) (h : Stmt.noLoops s = true) :
    Stmt.measures s = [] := by
  match s with
  | .cmd _ => rfl
  | .exit _ _ => rfl
  | .block _ ss _ =>
    rw [Stmt.noLoops_block] at h
    simp only [Stmt.measures]; exact Block.measures_nil_of_noLoops ss h
  | .ite _ ts es _ =>
    rw [Stmt.noLoops_ite, Bool.and_eq_true] at h
    simp only [Stmt.measures, Block.measures_nil_of_noLoops ts h.1,
      Block.measures_nil_of_noLoops es h.2, List.append_nil]
  | .loop _ _ _ _ _ => rw [Stmt.noLoops_loop] at h; cases h
  termination_by sizeOf s
/-- A loop-free list has no measure. -/
theorem Block.measures_nil_of_noLoops (ss : List (Stmt P C)) (h : Block.noLoops ss = true) :
    Block.measures ss = [] := by
  match ss with
  | [] => rfl
  | s :: rest =>
    rw [Block.noLoops_cons, Bool.and_eq_true] at h
    simp only [Block.measures, Stmt.measures_nil_of_noLoops s h.1,
      Block.measures_nil_of_noLoops rest h.2, List.append_nil]
  termination_by sizeOf ss
end

/-- A list has no loops exactly when its two parts have none. -/
theorem Block.noLoops_append (a b : List (Stmt P C)) :
    Block.noLoops (a ++ b) = (Block.noLoops a && Block.noLoops b) := by
  induction a with
  | nil => simp [Block.noLoops_nil]
  | cons s rest ih => simp only [List.cons_append, Block.noLoops_cons, ih, Bool.and_assoc]

section DefUseGrow
variable [HasVarsImp P C] [HasFvars P] [HasOps P] [HasOpsImp P C]
  [DecidableEq P.Ident]

omit [HasFvars P] [HasOps P] [DecidableEq P.Ident] in
/-- `Block.DefinedGrows` restricts to fewer protected names. -/
private theorem Block.DefinedGrows.sub {ns ms : List P.Ident}
    {source target : P.Ident → Bool} (h : Block.DefinedGrows ns source target)
    (hs : ∀ x ∈ ms, x ∈ ns) : Block.DefinedGrows ms source target :=
  ⟨h.1, fun x hx => h.2 x (hs x hx)⟩

mutual
/-- Def-use well-formedness survives growing the defined names, when they are unchanged
    on the names the statement declares. -/
theorem Stmt.defUse_grow (s : Stmt P C) (source target declared : P.Ident → Bool)
    (hrel : Block.DefinedGrows (Stmt.definedVars s false) source target)
    (hdu : Stmt.defUseWellFormed source declared s = true) :
    Stmt.defUseWellFormed target declared s = true := by
  match s with
  | .cmd c =>
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true] at hdu ⊢
    refine ⟨⟨⟨List.all_mono hrel.1 hdu.1.1.1, List.all_mono hrel.1 hdu.1.1.2⟩, ?_⟩, hdu.2⟩
    have hfresh := hdu.1.2
    rw [List.all_eq_true] at hfresh ⊢
    intro x hx
    rw [hrel.2 x hx]
    exact hfresh x hx
  | .block l bss md =>
    exact Block.defUse_grow bss source target declared (by simpa using hrel) hdu
  | .ite g tss ess md =>
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true] at hdu ⊢
    have hrel' : Block.DefinedGrows (Block.definedVars tss false ++ Block.definedVars ess false)
        source target := by simpa using hrel
    refine ⟨⟨⟨List.all_mono hrel.1 hdu.1.1.1, hdu.1.1.2⟩, ?_⟩, ?_⟩
    · exact Block.defUse_grow tss source target declared
        (hrel'.sub fun _ h => List.mem_append_left _ h) hdu.1.2
    · exact Block.defUse_grow ess source target declared
        (hrel'.sub fun _ h => List.mem_append_right _ h) hdu.2
  | .loop g m inv body md =>
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true] at hdu ⊢
    refine ⟨⟨⟨⟨⟨⟨List.all_mono hrel.1 hdu.1.1.1.1.1.1, hdu.1.1.1.1.1.2⟩,
      List.all_mono hrel.1 hdu.1.1.1.1.2⟩, hdu.1.1.1.2⟩,
      List.all_mono hrel.1 hdu.1.1.2⟩, hdu.1.2⟩, ?_⟩
    exact Block.defUse_grow body source target declared (by simpa using hrel) hdu.2
  | .exit l md => exact hdu
  termination_by sizeOf s

/-- Block form of `Stmt.defUse_grow`. -/
theorem Block.defUse_grow (ss : List (Stmt P C)) (source target declared : P.Ident → Bool)
    (hrel : Block.DefinedGrows (Block.definedVars ss false) source target)
    (hdu : Block.defUseWellFormed source declared ss = true) :
    Block.defUseWellFormed target declared ss = true := by
  match ss with
  | [] => rfl
  | s :: rest =>
    simp only [Block.defUseWellFormed, Bool.and_eq_true] at hdu ⊢
    have hrel' : Block.DefinedGrows (Stmt.definedVars s false ++ Block.definedVars rest false)
        source target := by simpa using hrel
    refine ⟨Stmt.defUse_grow s source target declared
      (hrel'.sub fun _ h => List.mem_append_left _ h) hdu.1, ?_⟩
    refine Block.defUse_grow rest _ _ declared ⟨fun x hx => ?_, fun x hx => ?_⟩ hdu.2
    · rw [Bool.or_eq_true] at hx ⊢
      exact hx.elim (fun h => .inl (hrel.1 x h)) .inr
    · simp only [hrel'.2 x (List.mem_append_right _ hx)]
  termination_by sizeOf ss
end

mutual
/-- Def-use well-formedness survives declaring more functions. -/
theorem Stmt.defUse_declared (s : Stmt P C) (defined d d' : P.Ident → Bool)
    (h : ∀ f, d f = true → d' f = true) (hdu : Stmt.defUseWellFormed defined d s = true) :
    Stmt.defUseWellFormed defined d' s = true := by
  match s with
  | .cmd c =>
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true] at hdu ⊢
    exact ⟨hdu.1, List.all_mono h hdu.2⟩
  | .block l bss md => exact Block.defUse_declared bss defined d d' h hdu
  | .ite g tss ess md =>
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true] at hdu ⊢
    exact ⟨⟨⟨hdu.1.1.1, List.all_mono h hdu.1.1.2⟩,
      Block.defUse_declared tss defined d d' h hdu.1.2⟩,
      Block.defUse_declared ess defined d d' h hdu.2⟩
  | .loop g m inv body md =>
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true] at hdu ⊢
    exact ⟨⟨⟨⟨⟨⟨hdu.1.1.1.1.1.1, List.all_mono h hdu.1.1.1.1.1.2⟩, hdu.1.1.1.1.2⟩,
      List.all_mono h hdu.1.1.1.2⟩, hdu.1.1.2⟩, List.all_mono h hdu.1.2⟩,
      Block.defUse_declared body defined d d' h hdu.2⟩
  | .exit l md => exact hdu
  termination_by sizeOf s

/-- Block form of `Stmt.defUse_declared`. -/
theorem Block.defUse_declared (ss : List (Stmt P C)) (defined d d' : P.Ident → Bool)
    (h : ∀ f, d f = true → d' f = true) (hdu : Block.defUseWellFormed defined d ss = true) :
    Block.defUseWellFormed defined d' ss = true := by
  match ss with
  | [] => rfl
  | s :: rest =>
    simp only [Block.defUseWellFormed, Bool.and_eq_true] at hdu ⊢
    exact ⟨Stmt.defUse_declared s defined d d' h hdu.1,
      Block.defUse_declared rest _ d d' h hdu.2⟩
  termination_by sizeOf ss
end

end DefUseGrow

/-! ## Def-use well-formedness depends only on the declared operators -/

section GetVars
variable [HasFvars P] [HasVarsImp P C]

/-- The variables a list reads are those its statements read. -/
theorem Block.getVars_eq_flatMap :
    ∀ ss : List (Stmt P C), Block.getVars ss = ss.flatMap Stmt.getVars
  | [] => rfl
  | s :: ss => by simp only [Block.getVars, List.flatMap_cons, Block.getVars_eq_flatMap ss]

end GetVars

section DefUseOps
variable [HasVarsImp P C] [HasFvars P] [HasOps P] [HasOpsImp P C] [DecidableEq P.Ident]

/-- `List.all` of a predicate depends only on its values on the list. -/
private theorem all_congr_mem {α : Type} {l : List α} {f g : α → Bool}
    (h : ∀ a ∈ l, f a = g a) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

mutual
/-- The def-use check of a statement reads the declared-functions predicate only on the
    statement's operators. -/
private theorem Stmt.defUseWellFormed_congr_ops (dv : P.Ident → Bool) {F F' : P.Ident → Bool} :
    ∀ (s : Stmt P C), (∀ o ∈ Stmt.getOps s, F o = F' o) →
      Stmt.defUseWellFormed dv F s = Stmt.defUseWellFormed dv F' s
  | .cmd c, h => by
    simp only [Stmt.defUseWellFormed, Stmt.getOps] at h ⊢
    rw [all_congr_mem h]
  | .block _ bss _, h => by
    simp only [Stmt.defUseWellFormed, Stmt.getOps] at h ⊢
    exact Block.defUseWellFormed_congr_ops dv bss h
  | .ite c t e _, h => by
    simp only [Stmt.defUseWellFormed, Stmt.getOps, List.mem_append] at h ⊢
    rw [all_congr_mem fun o ho => h o (.inl (.inl ho)),
      Block.defUseWellFormed_congr_ops dv t fun o ho => h o (.inl (.inr ho)),
      Block.defUseWellFormed_congr_ops dv e fun o ho => h o (.inr ho)]
  | .loop g m i b _, h => by
    simp only [Stmt.defUseWellFormed, Stmt.getOps, List.mem_append] at h ⊢
    rw [all_congr_mem fun o ho => h o (.inl (.inl (.inl ho))),
      all_congr_mem fun o ho => h o (.inl (.inl (.inr ho))),
      all_congr_mem fun o ho => h o (.inl (.inr ho)),
      Block.defUseWellFormed_congr_ops dv b fun o ho => h o (.inr ho)]
  | .exit _ _, _ => rfl

/-- The def-use check of a list reads the declared-functions predicate only on the list's
    operators. -/
theorem Block.defUseWellFormed_congr_ops (dv : P.Ident → Bool) {F F' : P.Ident → Bool} :
    ∀ (ss : Block P C), (∀ o ∈ Block.getOps ss, F o = F' o) →
      Block.defUseWellFormed dv F ss = Block.defUseWellFormed dv F' ss
  | [], _ => rfl
  | s :: rest, h => by
    simp only [Block.defUseWellFormed, Block.getOps, List.mem_append] at h ⊢
    rw [Stmt.defUseWellFormed_congr_ops dv s fun o ho => h o (.inl ho),
      Block.defUseWellFormed_congr_ops _ rest fun o ho => h o (.inr ho)]
end

mutual
/-- Every operator of a def-use well-formed statement is declared. -/
private theorem Stmt.getOps_declared (dv : P.Ident → Bool) {F : P.Ident → Bool} :
    ∀ (s : Stmt P C), Stmt.defUseWellFormed dv F s = true → ∀ o ∈ Stmt.getOps s, F o = true
  | .cmd c, h, o, ho => by
    simp only [Stmt.defUseWellFormed, Stmt.getOps, Bool.and_eq_true, List.all_eq_true] at h ho
    exact h.2 o ho
  | .block _ bss _, h, o, ho => Block.getOps_declared dv bss h o ho
  | .ite c t e _, h, o, ho => by
    simp only [Stmt.defUseWellFormed, Stmt.getOps, Bool.and_eq_true, List.all_eq_true,
      List.mem_append] at h ho
    obtain ⟨⟨⟨-, hc⟩, ht⟩, he⟩ := h
    rcases ho with (ho | ho) | ho
    · exact hc o ho
    · exact Block.getOps_declared dv t ht o ho
    · exact Block.getOps_declared dv e he o ho
  | .loop g m i b _, h, o, ho => by
    simp only [Stmt.defUseWellFormed, Stmt.getOps, Bool.and_eq_true, List.all_eq_true,
      List.mem_append] at h ho
    obtain ⟨⟨⟨⟨⟨⟨-, hg⟩, -⟩, hm⟩, -⟩, hi⟩, hb⟩ := h
    rcases ho with ((ho | ho) | ho) | ho
    · exact hg o ho
    · exact hm o ho
    · exact hi o ho
    · exact Block.getOps_declared dv b hb o ho
  | .exit _ _, _, _, ho => nomatch ho

/-- Every operator of a def-use well-formed list is declared. -/
theorem Block.getOps_declared (dv : P.Ident → Bool) {F : P.Ident → Bool} :
    ∀ (ss : Block P C), Block.defUseWellFormed dv F ss = true → ∀ o ∈ Block.getOps ss, F o = true
  | [], _, _, ho => nomatch ho
  | s :: rest, h, o, ho => by
    simp only [Block.defUseWellFormed, Block.getOps, Bool.and_eq_true, List.mem_append] at h ho
    exact ho.elim (Stmt.getOps_declared dv s h.1 o) (Block.getOps_declared _ rest h.2 o)
end

end DefUseOps

/-! ## Two `allSubstmts` predicates -/

mutual
/-- Every statement of a list passes `h` when every one passes `f` and `g`, and `f` and `g`
    give `h`. -/
theorem Block.allSubstmts_of2 {f g h : Stmt P C → Bool}
    (hfg : ∀ s, f s = true → g s = true → h s = true) :
    ∀ ss : List (Stmt P C), Block.allSubstmts f ss = true → Block.allSubstmts g ss = true →
      Block.allSubstmts h ss = true
  | [], _, _ => by simp [Block.allSubstmts]
  | s :: ss, hf, hg => by
    simp only [Block.allSubstmts, Bool.and_eq_true] at hf hg ⊢
    exact ⟨Stmt.allSubstmts_of2 hfg s hf.1 hg.1, Block.allSubstmts_of2 hfg ss hf.2 hg.2⟩

/-- Every substatement passes `h` when every one passes `f` and `g`, and `f` and `g` give `h`. -/
theorem Stmt.allSubstmts_of2 {f g h : Stmt P C → Bool}
    (hfg : ∀ s, f s = true → g s = true → h s = true) :
    ∀ s : Stmt P C, Stmt.allSubstmts f s = true → Stmt.allSubstmts g s = true →
      Stmt.allSubstmts h s = true
  | .cmd c, hf, hg => by
    rw [Stmt.allSubstmts_cmd] at hf hg ⊢; exact hfg _ hf hg
  | .exit l md, hf, hg => by
    rw [Stmt.allSubstmts_exit] at hf hg ⊢; exact hfg _ hf hg
  | .block l ss md, hf, hg => by
    rw [Stmt.allSubstmts_block, Bool.and_eq_true] at hf hg ⊢
    exact ⟨hfg _ hf.1 hg.1, Block.allSubstmts_of2 hfg ss hf.2 hg.2⟩
  | .ite c tss ess md, hf, hg => by
    rw [Stmt.allSubstmts_ite, Bool.and_eq_true, Bool.and_eq_true] at hf hg ⊢
    exact ⟨hfg _ hf.1 hg.1, Block.allSubstmts_of2 hfg tss hf.2.1 hg.2.1,
      Block.allSubstmts_of2 hfg ess hf.2.2 hg.2.2⟩
  | .loop gd m inv body md, hf, hg => by
    rw [Stmt.allSubstmts_loop, Bool.and_eq_true] at hf hg ⊢
    exact ⟨hfg _ hf.1 hg.1, Block.allSubstmts_of2 hfg body hf.2 hg.2⟩
end

/-- Every command of a concatenation satisfies `Q` when every command of each part does. -/
theorem Block.allCmds_append_true {Q : C → Bool} :
    ∀ {a b : List (Stmt P C)}, Block.allCmds Q a = true → Block.allCmds Q b = true →
      Block.allCmds Q (a ++ b) = true
  | [], _, _, hb => hb
  | _ :: _, _, ha, hb => by
    simp only [Block.allCmds, Bool.and_eq_true, List.cons_append] at ha ⊢
    exact ⟨ha.1, Block.allCmds_append_true ha.2 hb⟩

end -- public section

end Imperative
