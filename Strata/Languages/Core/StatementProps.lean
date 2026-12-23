/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Statement
public import Strata.DL.Imperative.StmtProps
import Strata.DL.Imperative.CmdProps
import Strata.Util.StateMProps
import Strata.Util.ListUtilsProps
import Strata.DL.Lambda.LExprWFProps
import Strata.DL.Lambda.LExprEvalFuelProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.DL.Lambda.LTyUnifyProps
import Strata.DL.Lambda.LTyProps
import all Strata.DL.Lambda.LExprWF
import all Strata.Languages.Core.Statement
import all Strata.DL.Imperative.Stmt
import all Strata.DL.Imperative.Cmd

/-! # Properties of Core statements

Per-constructor equations for `calledProcedureNames`, for call arguments, for `mapStmtTys` and
`mapStmtsTys` (defined through the well-founded `Stmt.mapExpr` and `Block.mapExpr`), the
identity laws `mapCmdTys_id` and `mapStmtsTys_id`, the inversions
`mapStmtTys_eq_*`, `mapStmtsTys_eq_*` and `mapCmdTys_eq_*` (a statement equal to an image under
`mapStmtTys` has the same constructor, with each part an image), and equations for
`Statement.noCalls` and `Statements.noCalls`. Mapping a statement list by the empty substitution
is the identity, and substituting ground types for every type variable of its declared types and
call type arguments makes it ground.

Key theorems: `Statements.calledProcedureNames_cons`, `Statement.calledProcedureNames_ite`,
`CallArg.getInputExprs_cons_*` and `CallArg.getLhs_cons_*`. `Statement.AllDeclTys.and_imp`
combines two properties of every declared type; `Statements.AllDeclTys.append` holds of a
concatenation; `Statement.AllDeclTys.of_mem_initTypes` carries
a property of every declared type to the list `initTypes`, and
`Statement.AllDeclTys.of_declaredTypes` derives one for a statement without calls from the types
it declares variables at. `Statement.AllDeclTys.of_stmtCollect`
derives a property of every declared type from a property of everything a collector gathers from
the declared types and call type arguments.

Def-use and annotation checks of command lists: `Statement.defUseWellFormed_check` (an
assertion or assumption), `Statements.defUseWellFormed_inits` (a list of `init`s),
`Statements.defUseWellFormed_noDefs` and `Statements.fvarTypesWellAnnotated_noDefs` (commands
defining nothing), and `Statements.extendTyping_inits` (the typing after a list of `init`s).

The commands of a statement at any depth (`stmtCmds`, `stmtsCmds`) have per-constructor
equations (`stmtsCmds_cons`, `stmtCmds_ite`, ...), and what a command of a list reads or writes,
the list reads or writes (`mem_vars_of_mem_stmtsCmds`), and what a statement or list defines at
any depth is what its commands define (`Statement.definedVars_eq_flatMap_stmtCmds`,
`Statements.definedVars_eq_flatMap_stmtsCmds`). The type arguments of a call of a ground body
are determined (`Statements.Ground.undetermined`).

The expressions `collectExprs` gathers have one equation per statement form
(`Statement.collectExprs_ite`, `Statements.collectExprs_cons`, …) and are mapped with the list
(`Statements.collectExprs_mapExpr`, `Statements.mapExprs_eq_block`); the collector forms are
`cmdCollect_mapExpr` and `stmtsCollect_mapExprs`, and the collector reads every expression a
statement or list holds (`stmtCollect_of_mem_collectExprs`, `stmtsCollect_of_mem_collectExprs`).
`Statement.mapExprs` has one equation per statement form (`Statement.mapExprs_cmd`,
`Statement.mapExprs_block`, `Statement.mapExprs_ite`, `Statement.mapExprs_loop`,
`Statement.mapExprs_exit`).
Running the monadic expression maps of a command, statement or list with a map whose runs return
a pure image gives that image
(`Command.mapExprM_run`, `Statement.mapExprM_run`, `Block.mapExprM_run`,
`Statements.mapExprsM_run`). Erasing annotations keeps the procedures a command and a statement
list call (`Command.calledProcedureNames_eraseAnnots`,
`Statements.calledProcedureNames_eraseAnnots`). -/

namespace Core

open Lambda Imperative

public section

/-- A standard command calls no procedure. -/
@[simp] theorem CmdExt.calledProcedureNames_cmd (c : Imperative.Cmd Expression) :
    CmdExt.calledProcedureNames (.cmd c) = [] := by
  simp only [CmdExt.calledProcedureNames, Command.callSites, List.map_nil]

/-- A call calls exactly its callee. -/
@[simp] theorem CmdExt.calledProcedureNames_call (pname : String)
    (tyArgs : Option (List Expression.Ty))
    (args : List (CallArg Expression)) (md : MetaData Expression) :
    CmdExt.calledProcedureNames (.call pname tyArgs args md) = [pname] := by
  simp only [CmdExt.calledProcedureNames, Command.callSites, List.map_cons, List.map_nil]

/-- A command statement calls exactly the procedures called by its command. -/
@[simp] theorem Statement.calledProcedureNames_cmd (c : Command) :
    Statement.calledProcedureNames (.cmd c) = CmdExt.calledProcedureNames c := by
  simp only [Statement.calledProcedureNames, CmdExt.calledProcedureNames, Statement.callSites]

/-- A block calls exactly the procedures called by its body. -/
@[simp] theorem Statement.calledProcedureNames_block (label : String) (b : Statements)
    (md : MetaData Expression) :
    Statement.calledProcedureNames (.block label b md) = Statements.calledProcedureNames b := by
  simp only [Statement.calledProcedureNames, Statements.calledProcedureNames, Statement.callSites]

/-- A conditional calls the procedures called by either branch. -/
@[simp] theorem Statement.calledProcedureNames_ite (cond : ExprOrNondet Expression)
    (thenb elseb : Statements) (md : MetaData Expression) :
    Statement.calledProcedureNames (.ite cond thenb elseb md)
      = Statements.calledProcedureNames thenb ++ Statements.calledProcedureNames elseb := by
  simp only [Statement.calledProcedureNames, Statements.calledProcedureNames, Statement.callSites,
    List.map_append]

/-- A loop calls exactly the procedures called by its body. -/
@[simp] theorem Statement.calledProcedureNames_loop (guard : ExprOrNondet Expression)
    (measure : Option Expression.Expr) (invariants : List (String × Expression.Expr))
    (b : Statements) (md : MetaData Expression) :
    Statement.calledProcedureNames (.loop guard measure invariants b md)
      = Statements.calledProcedureNames b := by
  simp only [Statement.calledProcedureNames, Statements.calledProcedureNames, Statement.callSites]

/-- Erasing a command's annotations keeps the procedure it calls. -/
theorem Command.calledProcedureNames_eraseAnnots (c : Command) :
    (Command.eraseAnnots c).callSites.map (·.procName) = c.callSites.map (·.procName) := by
  rcases c with c | _
  · cases c <;> rename_i e _ <;> try cases e
    all_goals rfl
  · rfl

/-- Erasing the annotations of statements keeps the procedures they call. -/
theorem Statements.calledProcedureNames_eraseAnnots (ss : List Statement) :
    Statements.calledProcedureNames (Statements.eraseAnnots ss) =
      Statements.calledProcedureNames ss := by
  unfold Statements.eraseAnnots
  induction ss using Block.mapExpr.induct (motive1 := fun s =>
      Statement.calledProcedureNames (Stmt.mapExpr Lambda.LExpr.eraseTypes Command.eraseAnnots s) =
        Statement.calledProcedureNames s)
  all_goals simp_all only [Stmt.mapExpr, Block.mapExpr, Statement.calledProcedureNames,
    Statements.calledProcedureNames, Statement.callSites, Statements.callSites, List.map_append,
    Command.calledProcedureNames_eraseAnnots]

/-- An exit statement calls no procedure. -/
@[simp] theorem Statement.calledProcedureNames_exit (label : String) (md : MetaData Expression) :
    Statement.calledProcedureNames (.exit label md) = [] := by
  simp only [Statement.calledProcedureNames, Statement.callSites, List.map_nil]

/-- An empty statement list calls no procedure. -/
@[simp] theorem Statements.calledProcedureNames_nil :
    Statements.calledProcedureNames [] = [] := by
  simp only [Statements.calledProcedureNames, Statements.callSites, List.map_nil]

/-- A nonempty statement list calls the procedures called by its head and tail. -/
@[simp] theorem Statements.calledProcedureNames_cons (s : Statement) (ss : Statements) :
    Statements.calledProcedureNames (s :: ss)
      = Statement.calledProcedureNames s ++ Statements.calledProcedureNames ss := by
  simp only [Statements.calledProcedureNames, Statement.calledProcedureNames,
    Statements.callSites, List.map_append]

/-- Called procedure names distribute over statement-list append. -/
@[simp] theorem Statements.calledProcedureNames_append (as bs : List Statement) :
    Statements.calledProcedureNames (as ++ bs)
      = Statements.calledProcedureNames as ++ Statements.calledProcedureNames bs := by
  induction as with
  | nil => simp
  | cons a as ih => simp only [List.cons_append, Statements.calledProcedureNames_cons, ih,
      List.append_assoc]

/-- An input argument contributes its expression to the call inputs. -/
theorem CallArg.getInputExprs_cons_inArg (e : Expression.Expr)
    (rest : List (CallArg Expression)) :
    CallArg.getInputExprs (.inArg e :: rest) = e :: CallArg.getInputExprs rest := by
  simp [CallArg.getInputExprs, Calls.getInputExprs]

/-- An in-out argument contributes an unannotated variable expression to the call inputs. -/
theorem CallArg.getInputExprs_cons_inoutArg (id : Expression.Ident)
    (rest : List (CallArg Expression)) :
    CallArg.getInputExprs (.inoutArg id :: rest)
      = LExpr.read Core.coreLoc id none :: CallArg.getInputExprs rest := by
  rfl

/-- An output argument contributes no expression to the call inputs. -/
theorem CallArg.getInputExprs_cons_outArg (id : Expression.Ident)
    (rest : List (CallArg Expression)) :
    CallArg.getInputExprs (.outArg id :: rest) = CallArg.getInputExprs rest := by
  simp [CallArg.getInputExprs, Calls.getInputExprs]

/-- An input argument contributes no assigned variable. -/
theorem CallArg.getLhs_cons_inArg (e : Expression.Expr)
    (rest : List (CallArg Expression)) :
    CallArg.getLhs (.inArg e :: rest) = CallArg.getLhs rest := by
  simp [CallArg.getLhs]

/-- An in-out argument contributes its identifier to the assigned variables. -/
theorem CallArg.getLhs_cons_inoutArg (id : Expression.Ident)
    (rest : List (CallArg Expression)) :
    CallArg.getLhs (.inoutArg id :: rest) = id :: CallArg.getLhs rest := by
  simp [CallArg.getLhs]

/-- An output argument contributes its identifier to the assigned variables. -/
theorem CallArg.getLhs_cons_outArg (id : Expression.Ident)
    (rest : List (CallArg Expression)) :
    CallArg.getLhs (.outArg id :: rest) = id :: CallArg.getLhs rest := by
  simp [CallArg.getLhs]

/-- Rewriting a command's type annotations with `f` rewrites the type arguments and the `inArg`
    expressions of the call it is, if any, and leaves the rest of the call alone. -/
theorem Command.callSites_mapCmdTys (f : LMonoTy → LMonoTy) (c : Command) :
    Command.callSites (mapCmdTys f c) =
      (Command.callSites c).map fun cs =>
        { cs with tyArgs := cs.tyArgs.map (·.map (mapLTyTys f)),
                  args := cs.args.map (CallArg.mapInput (mapExprTys f)) } := by
  cases c with
  | cmd cc => cases cc <;> rfl
  | call => rfl

/-- `replaceInArgs` keeps the assigned variables of a call. -/
theorem CallArg.getLhs_replaceInArgs (args : List (CallArg Expression))
    (es : List Expression.Expr) :
    CallArg.getLhs (CallArg.replaceInArgs args es) = CallArg.getLhs args := by
  simp only [CallArg.replaceInArgs]
  induction args generalizing es with
  | nil => rfl
  | cons a rest ih =>
    simp only [CallArg.getLhs] at ih ⊢
    match a, es with
    | .inArg _, e :: es => simp [CallArg.replaceInArgs.go, ih]
    | .inArg _, [] => simp [CallArg.replaceInArgs.go, ih]
    | .inoutArg _, e :: es => simp [CallArg.replaceInArgs.go, ih]
    | .inoutArg _, [] => simp [CallArg.replaceInArgs.go, ih]
    | .outArg _, es => simp [CallArg.replaceInArgs.go, ih]

/-- Each input after `replaceInArgs` is a replacement or an assigned variable of the call. -/
theorem CallArg.mem_getInputExprs_replaceInArgs :
    ∀ (args : List (CallArg Expression)) (es : List Expression.Expr),
      (CallArg.getInputExprs args).length ≤ es.length →
      ∀ e ∈ CallArg.getInputExprs (CallArg.replaceInArgs args es),
        e ∈ es ∨ ∃ id ∈ CallArg.getLhs args, e = LExpr.read Core.coreLoc id none := by
  intro args
  simp only [CallArg.replaceInArgs]
  induction args with
  | nil =>
    intro es _ e he
    simp only [CallArg.replaceInArgs.go, CallArg.getInputExprs, Calls.getInputExprs,
      List.filterMap_nil, List.not_mem_nil] at he
  | cons a rest ih =>
    intro es hlen e he
    match a, es with
    | .inArg e0, e1 :: es1 =>
      simp only [CallArg.replaceInArgs.go, CallArg.getInputExprs_cons_inArg,
        List.mem_cons] at he
      simp only [CallArg.getInputExprs_cons_inArg, List.length_cons] at hlen
      rcases he with rfl | he
      · exact Or.inl (List.mem_cons_self ..)
      · rcases ih es1 (by omega) e he with hmem | ⟨id, hid, heq⟩
        · exact Or.inl (List.mem_cons_of_mem _ hmem)
        · exact Or.inr ⟨id, by simpa [CallArg.getLhs_cons_inArg] using hid, heq⟩
    | .inArg e0, [] =>
      simp only [CallArg.getInputExprs_cons_inArg, List.length_cons, List.length_nil] at hlen
      omega
    | .inoutArg id0, e1 :: es1 =>
      simp only [CallArg.replaceInArgs.go, CallArg.getInputExprs_cons_inoutArg,
        List.mem_cons] at he
      simp only [CallArg.getInputExprs_cons_inoutArg, List.length_cons] at hlen
      rcases he with rfl | he
      · exact Or.inr ⟨id0, by simp [CallArg.getLhs_cons_inoutArg], rfl⟩
      · rcases ih es1 (by omega) e he with hmem | ⟨id, hid, heq⟩
        · exact Or.inl (List.mem_cons_of_mem _ hmem)
        · exact Or.inr ⟨id, by simp [CallArg.getLhs_cons_inoutArg, hid], heq⟩
    | .inoutArg id0, [] =>
      simp only [CallArg.getInputExprs_cons_inoutArg, List.length_cons,
        List.length_nil] at hlen
      omega
    | .outArg id0, es =>
      simp only [CallArg.replaceInArgs.go, CallArg.getInputExprs_cons_outArg] at he
      simp only [CallArg.getInputExprs_cons_outArg] at hlen
      rcases ih es hlen e he with hmem | ⟨id, hid, heq⟩
      · exact Or.inl hmem
      · exact Or.inr ⟨id, by simp [CallArg.getLhs_cons_outArg, hid], heq⟩

/-- Each input expression after `replaceInArgs` is the replacement at that position or the bare
    variable the original arguments held there. -/
theorem CallArg.getInputExprs_replaceInArgs_getElem? :
    ∀ (args : List (CallArg Expression)) (newExprs : List Expression.Expr),
      newExprs.length = (CallArg.getInputExprs args).length →
      ∀ i : Nat, (CallArg.getInputExprs (CallArg.replaceInArgs args newExprs))[i]? = newExprs[i]? ∨
        ∃ id, (CallArg.getInputExprs args)[i]? = some
            (LExpr.read Core.coreLoc id none : Expression.Expr) ∧
          (CallArg.getInputExprs (CallArg.replaceInArgs args newExprs))[i]?
            = some (LExpr.read Core.coreLoc id none : Expression.Expr) := by
  intro args
  simp only [CallArg.replaceInArgs]
  induction args with
  | nil =>
    intro newExprs hlen i
    left
    simp only [CallArg.getInputExprs, Calls.getInputExprs, CallArg.replaceInArgs.go,
      List.filterMap_nil, List.getElem?_nil]
    simp only [CallArg.getInputExprs, Calls.getInputExprs, List.filterMap_nil, List.length_nil]
      at hlen
    rw [List.length_eq_zero_iff.mp hlen]
    simp
  | cons a rest ih =>
    intro newExprs hlen i
    match a, newExprs with
    | .inArg e0, e1 :: rest2 =>
      simp only [CallArg.getInputExprs_cons_inArg, List.length_cons] at hlen
      match i with
      | 0 => left; simp [CallArg.replaceInArgs.go, CallArg.getInputExprs_cons_inArg]
      | n + 1 =>
        rcases ih rest2 (by omega) n with hl | ⟨id, h1, h2⟩
        · left; simpa [CallArg.replaceInArgs.go, CallArg.getInputExprs_cons_inArg] using hl
        · refine Or.inr ⟨id, ?_, ?_⟩
          · simpa [CallArg.getInputExprs_cons_inArg] using h1
          · simpa [CallArg.replaceInArgs.go, CallArg.getInputExprs_cons_inArg] using h2
    | .inArg e0, [] =>
      simp only [CallArg.getInputExprs_cons_inArg, List.length_cons, List.length_nil] at hlen
      omega
    | .inoutArg id0, e1 :: rest2 =>
      simp only [CallArg.getInputExprs_cons_inoutArg, List.length_cons] at hlen
      match i with
      | 0 =>
        refine Or.inr ⟨id0, ?_, ?_⟩
        · simp [CallArg.getInputExprs_cons_inoutArg]
        · simp [CallArg.replaceInArgs.go, CallArg.getInputExprs_cons_inoutArg]
      | n + 1 =>
        rcases ih rest2 (by omega) n with hl | ⟨id, h1, h2⟩
        · left; simpa [CallArg.replaceInArgs.go, CallArg.getInputExprs_cons_inoutArg] using hl
        · refine Or.inr ⟨id, ?_, ?_⟩
          · simpa [CallArg.getInputExprs_cons_inoutArg] using h1
          · simpa [CallArg.replaceInArgs.go, CallArg.getInputExprs_cons_inoutArg] using h2
    | .inoutArg id0, [] =>
      simp only [CallArg.getInputExprs_cons_inoutArg, List.length_cons, List.length_nil] at hlen
      omega
    | .outArg id0, rest2 =>
      simp only [CallArg.getInputExprs_cons_outArg] at hlen
      rcases ih rest2 hlen i with hl | ⟨id, h1, h2⟩
      · left; simpa [CallArg.replaceInArgs.go, CallArg.getInputExprs_cons_outArg] using hl
      · refine Or.inr ⟨id, ?_, ?_⟩
        · simpa [CallArg.getInputExprs_cons_outArg] using h1
        · simpa [CallArg.replaceInArgs.go, CallArg.getInputExprs_cons_outArg] using h2

/-- Mapping type annotations over a command statement maps them over the
    command. -/
theorem mapStmtTys_cmd (f : LMonoTy → LMonoTy) (c : Command) :
    mapStmtTys f (.cmd c) = .cmd (mapCmdTys f c) := by
  simp only [mapStmtTys, Stmt.mapExpr]

/-- Mapping type annotations over a command maps them over its expressions and its declared
    type (`mapCmdWith`). -/
theorem mapCmdTys_eq_mapCmdWith (f : LMonoTy → LMonoTy) :
    mapCmdTys f = mapCmdWith (mapExprTys f) f := by
  funext c
  simp only [mapCmdTys]

/-- Mapping type annotations over an `init` command maps its type and its initializer. -/
theorem mapCmdTys_init (f : LMonoTy → LMonoTy) (x : Expression.Ident) (ty : LTy)
    (e : ExprOrNondet Expression) (md : MetaData Expression) :
    mapCmdTys f (.cmd (.init x ty e md)) =
      .cmd (.init x (mapLTyTys f ty) (e.map (mapExprTys f)) md) := by
  simp only [mapCmdTys, mapCmdWith]

/-- Mapping type annotations over a `set` command maps its right-hand side. -/
theorem mapCmdTys_set (f : LMonoTy → LMonoTy) (x : Expression.Ident)
    (e : ExprOrNondet Expression) (md : MetaData Expression) :
    mapCmdTys f (.cmd (.set x e md)) = .cmd (.set x (e.map (mapExprTys f)) md) := by
  simp only [mapCmdTys, mapCmdWith]

/-- Mapping type annotations over an `assert` command maps its condition. -/
theorem mapCmdTys_assert (f : LMonoTy → LMonoTy) (l : String) (b : Expression.Expr)
    (md : MetaData Expression) :
    mapCmdTys f (.cmd (.assert l b md)) = .cmd (.assert l (mapExprTys f b) md) := by
  simp only [mapCmdTys, mapCmdWith]

/-- Mapping type annotations over a `check` command maps its condition. -/
theorem mapCmdTys_check (f : LMonoTy → LMonoTy) (l : String) (b : Expression.Expr)
    (md : MetaData Expression) :
    mapCmdTys f (.cmd (.check l b md)) = .cmd (.check l (mapExprTys f b) md) := by
  simp only [mapCmdTys, mapCmdWith]

/-- Mapping type annotations over an `assume` command maps its condition. -/
theorem mapCmdTys_assume (f : LMonoTy → LMonoTy) (l : String) (b : Expression.Expr)
    (md : MetaData Expression) :
    mapCmdTys f (.cmd (.assume l b md)) = .cmd (.assume l (mapExprTys f b) md) := by
  simp only [mapCmdTys, mapCmdWith]

/-- Mapping type annotations over a `cover` command maps its condition. -/
theorem mapCmdTys_cover (f : LMonoTy → LMonoTy) (l : String) (b : Expression.Expr)
    (md : MetaData Expression) :
    mapCmdTys f (.cmd (.cover l b md)) = .cmd (.cover l (mapExprTys f b) md) := by
  simp only [mapCmdTys, mapCmdWith]

/-- Mapping type annotations over a call maps its type arguments and its input expressions. -/
theorem mapCmdTys_call (f : LMonoTy → LMonoTy) (n : String) (tyArgs : Option (List LTy))
    (args : List (CallArg Expression)) (md : MetaData Expression) :
    mapCmdTys f (.call n tyArgs args md) =
      .call n (tyArgs.map (·.map (mapLTyTys f))) (args.map (CallArg.mapInput (mapExprTys f)))
        md := by
  simp only [mapCmdTys, mapCmdWith]

/-- Mapping type annotations over a base command gives a base command. -/
theorem mapCmdTys_cmd_exists (f : LMonoTy → LMonoTy) (c0 : Imperative.Cmd Expression) :
    ∃ c, mapCmdTys f (.cmd c0) = (.cmd c : Command) := by
  cases c0 with
  | init x ty e md => exact ⟨_, mapCmdTys_init ..⟩
  | set x e md => exact ⟨_, mapCmdTys_set ..⟩
  | assert l b md => exact ⟨_, mapCmdTys_assert ..⟩
  | check l b md => exact ⟨_, mapCmdTys_check ..⟩
  | assume l b md => exact ⟨_, mapCmdTys_assume ..⟩
  | cover l b md => exact ⟨_, mapCmdTys_cover ..⟩

/-- A base command that is the type-annotation image of a command comes from a base command. -/
theorem mapCmdTys_eq_cmd {f : LMonoTy → LMonoTy} {c0 : Command} {c : Imperative.Cmd Expression}
    (h : (.cmd c : Command) = mapCmdTys f c0) : ∃ c1, c0 = .cmd c1 := by
  cases c0 with
  | cmd c1 => exact ⟨c1, rfl⟩
  | call n tyArgs args md => rw [mapCmdTys_call] at h; cases h

/-- A call that is the type-annotation image of a command comes from a call of the same
    procedure, by the image of its type arguments and its input expressions. -/
theorem mapCmdTys_eq_call {f : LMonoTy → LMonoTy} {c0 : Command} {n : String}
    {tyArgs' : Option (List LTy)} {args' : List (CallArg Expression)} {md : MetaData Expression}
    (h : (.call n tyArgs' args' md : Command) = mapCmdTys f c0) :
    ∃ tyArgs args, c0 = .call n tyArgs args md ∧
      tyArgs' = tyArgs.map (·.map (mapLTyTys f)) ∧
      args' = args.map (CallArg.mapInput (mapExprTys f)) := by
  cases c0 with
  | cmd c1 =>
    obtain ⟨c2, hc2⟩ := mapCmdTys_cmd_exists f c1
    rw [hc2] at h
    cases h
  | call n0 tyArgs0 args0 md0 =>
    rw [mapCmdTys_call] at h
    obtain ⟨rfl, htyArgs, hargs, rfl⟩ := CmdExt.call.inj h
    exact ⟨tyArgs0, args0, rfl, htyArgs, hargs⟩

/-- Mapping an expression's type annotations preserves its free term variables. -/
theorem getFvars_mapExprTys (f : LMonoTy → LMonoTy) (e : Expression.Expr) :
    HasFvars.getFvars (mapExprTys f e) = HasFvars.getFvars e :=
  Lambda.getVars_replaceUserProvidedType e f

/-- Mapping type annotations over a labeled block maps them over its body. -/
theorem mapStmtTys_block (f : LMonoTy → LMonoTy) (l : String) (bss : List Statement)
    (md : MetaData Expression) :
    mapStmtTys f (.block l bss md) = .block l (mapStmtsTys f bss) md := by
  simp only [mapStmtTys, mapStmtsTys, Stmt.mapExpr]

/-- Mapping type annotations over a conditional maps them over its condition
    and both branches. -/
theorem mapStmtTys_ite (f : LMonoTy → LMonoTy) (cond : ExprOrNondet Expression)
    (tss ess : List Statement) (md : MetaData Expression) :
    mapStmtTys f (.ite cond tss ess md) =
      .ite (cond.map (mapExprTys f ·)) (mapStmtsTys f tss) (mapStmtsTys f ess) md := by
  cases cond <;> simp only [mapStmtTys, mapStmtsTys, Stmt.mapExpr, ExprOrNondet.map]

/-- Mapping type annotations over a loop maps them over its guard, measure,
    invariants and body. -/
theorem mapStmtTys_loop (f : LMonoTy → LMonoTy) (g : ExprOrNondet Expression)
    (m : Option Expression.Expr) (i : List (String × Expression.Expr))
    (bss : List Statement) (md : MetaData Expression) :
    mapStmtTys f (.loop g m i bss md) =
      .loop (g.map (mapExprTys f ·)) (m.map (mapExprTys f ·))
        (i.map (fun (l, e) => (l, mapExprTys f e))) (mapStmtsTys f bss) md := by
  cases g <;> simp only [mapStmtTys, mapStmtsTys, Stmt.mapExpr, ExprOrNondet.map]

/-- Mapping type annotations leaves an exit unchanged. -/
theorem mapStmtTys_exit (f : LMonoTy → LMonoTy) (l : String)
    (md : MetaData Expression) :
    mapStmtTys f (.exit l md) = .exit l md := by
  simp only [mapStmtTys, Stmt.mapExpr]

/-- Mapping type annotations over the empty statement list gives the empty
    list. -/
theorem mapStmtsTys_nil (f : LMonoTy → LMonoTy) : mapStmtsTys f [] = [] := by
  simp only [mapStmtsTys, Block.mapExpr]

/-- Mapping type annotations over a statement list maps them over its head and
    its tail. -/
theorem mapStmtsTys_cons (f : LMonoTy → LMonoTy) (s : Statement) (rest : List Statement) :
    mapStmtsTys f (s :: rest) = mapStmtTys f s :: mapStmtsTys f rest := by
  simp only [mapStmtTys, mapStmtsTys, Block.mapExpr]

/-- Mapping the type annotations over a list maps them over each statement. -/
theorem mapStmtsTys_eq_map (g : LMonoTy → LMonoTy) (ss : List Statement) :
    mapStmtsTys g ss = ss.map (mapStmtTys g) :=
  Block.mapExpr_eq_map _ _ ss

/-- Mapping type annotations over an appended list maps them over both parts. -/
theorem mapStmtsTys_append (g : LMonoTy → LMonoTy) (a b : List Statement) :
    mapStmtsTys g (a ++ b) = mapStmtsTys g a ++ mapStmtsTys g b :=
  Block.mapExpr_append _ _ a b

/-- Mapping type annotations over statements built from each invariant maps them over the
    invariants, when it maps them over the expression of each built statement. -/
theorem mapStmtsTys_mapIdx (g : LMonoTy → LMonoTy) (inv : List (String × Expression.Expr))
    (mk : Nat → String → Expression.Expr → Statement)
    (hmk : ∀ i l e, mapStmtTys g (mk i l e) = mk i l (mapExprTys g e)) :
    mapStmtsTys g (inv.mapIdx fun i (l, e) => mk i l e) =
      (inv.map fun (l, e) => (l, mapExprTys g e)).mapIdx fun i (l, e) => mk i l e := by
  rw [mapStmtsTys_eq_map]
  apply List.ext_getElem (by simp only [List.length_map, List.length_mapIdx])
  intro i h₁ h₂
  simp only [List.getElem_map, List.getElem_mapIdx, hmk]

/-- Mapping type annotations over the concatenated statement lists built from each invariant
    maps them over the invariants, when it maps them over the expression of each built list. -/
theorem mapStmtsTys_flatten_mapIdx (g : LMonoTy → LMonoTy) :
    ∀ (inv : List (String × Expression.Expr))
      (mk : Nat → String → Expression.Expr → List Statement),
    (∀ i l e, mapStmtsTys g (mk i l e) = mk i l (mapExprTys g e)) →
    mapStmtsTys g (inv.mapIdx fun i (l, e) => mk i l e).flatten =
      ((inv.map fun (l, e) => (l, mapExprTys g e)).mapIdx fun i (l, e) => mk i l e).flatten
  | [], _, _ => mapStmtsTys_nil g
  | (l, e) :: inv, mk, hmk => by
    simp only [List.mapIdx_cons, List.map_cons, List.flatten_cons, mapStmtsTys_append, hmk]
    exact congrArg _ (mapStmtsTys_flatten_mapIdx g inv (fun i => mk (i + 1)) fun i => hmk (i + 1))

/-- Mapping the type annotations of a command by the identity leaves it unchanged. -/
theorem mapCmdTys_id (c : Command) : mapCmdTys id c = c := by
  have hid : mapExprTys (T := CoreLParams) id = id := Lambda.mapExprTys_id
  have hargs : ∀ args : List (CallArg Expression), args.map (CallArg.mapInput id) = args :=
    fun args => by
      conv => rhs; rw [← List.map_id args]
      exact List.map_congr_left fun a _ => by cases a <;> rfl
  cases c with
  | cmd cc =>
    cases cc with
    | init x ty e md =>
      cases ty; cases e <;> simp [mapCmdTys, mapCmdWith, mapLTyTys, ExprOrNondet.map, hid]
    | set x e md => cases e <;> simp [mapCmdTys, mapCmdWith, ExprOrNondet.map, hid]
    | _ => simp [mapCmdTys, mapCmdWith, hid]
  | call n tyArgs args md =>
    cases tyArgs with
    | none => simp [mapCmdTys, mapCmdWith, hid, hargs]
    | some tys =>
      have htys : tys.map (mapLTyTys id) = tys := by
        conv => rhs; rw [← List.map_id tys]
        exact List.map_congr_left fun t _ => by cases t; rfl
      simp [mapCmdTys, mapCmdWith, hid, hargs, htys]

/-- Mapping the type annotations of a list of statements by the identity leaves it
    unchanged. -/
theorem mapStmtsTys_id (ss : List Statement) : mapStmtsTys id ss = ss := by
  induction ss using Block.mapExpr.induct (motive1 := fun s => mapStmtTys id s = s) with
  | case1 c => rw [mapStmtTys_cmd, mapCmdTys_id]
  | _ =>
    simp_all [mapStmtTys_block, mapStmtTys_ite, mapStmtTys_loop, mapStmtTys_exit,
      mapStmtsTys_nil, mapStmtsTys_cons, ExprOrNondet.map]

/-- Mapping the type annotations of a list of statements by the empty substitution leaves it
    unchanged. -/
theorem Statements.mapStmtsTys_subst_empty (ss : List Statement) :
    mapStmtsTys (LMonoTy.subst Subst.empty) ss = ss := by
  have hid : LMonoTy.subst Subst.empty = id := by
    funext m
    exact LMonoTy.subst_nil m
  rw [hid]
  exact mapStmtsTys_id ss

/-- Mapping a type scheme by the identity leaves it unchanged. -/
theorem mapLTyTys_id (ty : Expression.Ty) : mapLTyTys id ty = ty := by
  cases ty; rfl

/-- Mapping the type annotations of a statement by the identity leaves it unchanged. -/
theorem mapStmtTys_id (s : Statement) : mapStmtTys id s = s := by
  simpa [mapStmtsTys_cons, mapStmtsTys_nil] using mapStmtsTys_id [s]

/-- Mapping the type annotations of a statement by the empty substitution leaves it
    unchanged. -/
theorem Statement.mapStmtTys_subst_empty (s : Statement) :
    mapStmtTys (LMonoTy.subst Subst.empty) s = s := by
  simpa [mapStmtsTys_cons, mapStmtsTys_nil] using Statements.mapStmtsTys_subst_empty [s]

mutual

/-- Substituting ground monotypes for the type parameters `as` in a statement whose declared
    types and call type arguments are monotypes over `as` leaves it ground. -/
theorem Statement.ground_mapStmtTys {S : Subst} {as : List TyIdentifier}
    (hS : ∀ a ∈ as, (LMonoTy.subst S (.ftvar a)).IsGround) :
    ∀ s : Statement,
      Statement.AllDeclTys
        (fun ty => ∃ τ, ty = .forAll [] τ ∧ ∀ a ∈ LMonoTy.freeVars τ, a ∈ as) s →
        Statement.Ground (mapStmtTys (LMonoTy.subst S) s)
  | .cmd (.cmd (.init x ty e md)), hs => by
    obtain ⟨τ, rfl, hτ⟩ := hs
    rw [mapStmtTys_cmd, mapCmdTys_init]
    exact ⟨_, rfl, LMonoTy.subst_isGround fun a ha => hS a (hτ a ha)⟩
  | .cmd (.cmd (.set x e md)), _ => by
    rw [mapStmtTys_cmd, mapCmdTys_set]; trivial
  | .cmd (.cmd (.assert l b md)), _ => by
    rw [mapStmtTys_cmd, mapCmdTys_assert]; trivial
  | .cmd (.cmd (.check l b md)), _ => by
    rw [mapStmtTys_cmd, mapCmdTys_check]; trivial
  | .cmd (.cmd (.assume l b md)), _ => by
    rw [mapStmtTys_cmd, mapCmdTys_assume]; trivial
  | .cmd (.cmd (.cover l b md)), _ => by
    rw [mapStmtTys_cmd, mapCmdTys_cover]; trivial
  | .cmd (.call pname tyArgs args md), hs => by
    rw [mapStmtTys_cmd, mapCmdTys_call]
    intro tys htys ty hty
    cases tyArgs with
    | none => exact nomatch htys
    | some tys0 =>
      simp only [Option.map_some, Option.some.injEq] at htys
      subst htys
      obtain ⟨ty0, hty0, rfl⟩ := List.mem_map.1 hty
      obtain ⟨τ, rfl, hτ⟩ := hs tys0 rfl ty0 hty0
      exact ⟨_, rfl, LMonoTy.subst_isGround fun a ha => hS a (hτ a ha)⟩
  | .block l body md, hs => by
    rw [mapStmtTys_block]
    exact Statements.ground_mapStmtsTys hS body hs
  | .ite c thenb elseb md, hs => by
    rw [mapStmtTys_ite]
    exact ⟨Statements.ground_mapStmtsTys hS thenb hs.1,
      Statements.ground_mapStmtsTys hS elseb hs.2⟩
  | .loop g m i body md, hs => by
    rw [mapStmtTys_loop]
    exact Statements.ground_mapStmtsTys hS body hs
  | .exit l md, _ => by
    rw [mapStmtTys_exit]; trivial

/-- Substituting ground monotypes for the type parameters `as` in a list of statements whose
    declared types and call type arguments are monotypes over `as` leaves it ground. -/
theorem Statements.ground_mapStmtsTys {S : Subst} {as : List TyIdentifier}
    (hS : ∀ a ∈ as, (LMonoTy.subst S (.ftvar a)).IsGround) :
    ∀ ss : List Statement,
      Statements.AllDeclTys
        (fun ty => ∃ τ, ty = .forAll [] τ ∧ ∀ a ∈ LMonoTy.freeVars τ, a ∈ as) ss →
        Statements.Ground (mapStmtsTys (LMonoTy.subst S) ss)
  | [], _ => by
    rw [mapStmtsTys_nil]; trivial
  | s :: ss, hs => by
    rw [mapStmtsTys_cons]
    exact ⟨Statement.ground_mapStmtTys hS s hs.1, Statements.ground_mapStmtsTys hS ss hs.2⟩

end

/-! ## Statements whose annotations were mapped, one constructor at a time -/

/-- A command statement that is the type-annotation image of a statement comes from a command
    statement, by the image of its command. -/
theorem mapStmtTys_eq_cmd {f : LMonoTy → LMonoTy} {s0 : Statement} {c : Command}
    (h : (.cmd c : Statement) = mapStmtTys f s0) : ∃ c0, s0 = .cmd c0 ∧ c = mapCmdTys f c0 := by
  cases s0 with
  | cmd c0 =>
    rw [mapStmtTys_cmd] at h
    exact ⟨c0, rfl, Stmt.cmd.inj h⟩
  | block => rw [mapStmtTys_block] at h; cases h
  | ite => rw [mapStmtTys_ite] at h; cases h
  | loop => rw [mapStmtTys_loop] at h; cases h
  | exit => rw [mapStmtTys_exit] at h; cases h

/-- A block statement that is the type-annotation image of a statement comes from a block
    statement with the same label, by the image of its body. -/
theorem mapStmtTys_eq_block {f : LMonoTy → LMonoTy} {s0 : Statement} {l : String}
    {body : List Statement} {md : MetaData Expression}
    (h : (.block l body md : Statement) = mapStmtTys f s0) :
    ∃ body0, s0 = .block l body0 md ∧ body = mapStmtsTys f body0 := by
  cases s0 with
  | cmd => rw [mapStmtTys_cmd] at h; cases h
  | block l0 body0 md0 =>
    rw [mapStmtTys_block] at h
    obtain ⟨rfl, hbody, rfl⟩ := Stmt.block.inj h
    exact ⟨body0, rfl, hbody⟩
  | ite => rw [mapStmtTys_ite] at h; cases h
  | loop => rw [mapStmtTys_loop] at h; cases h
  | exit => rw [mapStmtTys_exit] at h; cases h

/-- A conditional statement that is the type-annotation image of a statement comes from a
    conditional statement, by the image of its condition and both branches. -/
theorem mapStmtTys_eq_ite {f : LMonoTy → LMonoTy} {s0 : Statement}
    {c : ExprOrNondet Expression} {tss ess : List Statement} {md : MetaData Expression}
    (h : (.ite c tss ess md : Statement) = mapStmtTys f s0) :
    ∃ c0 tss0 ess0, s0 = .ite c0 tss0 ess0 md ∧ c = c0.map (mapExprTys f ·) ∧
      tss = mapStmtsTys f tss0 ∧ ess = mapStmtsTys f ess0 := by
  cases s0 with
  | cmd => rw [mapStmtTys_cmd] at h; cases h
  | block => rw [mapStmtTys_block] at h; cases h
  | ite c0 tss0 ess0 md0 =>
    rw [mapStmtTys_ite] at h
    obtain ⟨hc, htss, hess, rfl⟩ := Stmt.ite.inj h
    exact ⟨c0, tss0, ess0, rfl, hc, htss, hess⟩
  | loop => rw [mapStmtTys_loop] at h; cases h
  | exit => rw [mapStmtTys_exit] at h; cases h

/-- A loop statement that is the type-annotation image of a statement comes from a loop
    statement, by the image of its guard, measure, invariants and body. -/
theorem mapStmtTys_eq_loop {f : LMonoTy → LMonoTy} {s0 : Statement}
    {g : ExprOrNondet Expression} {m : Option Expression.Expr}
    {i : List (String × Expression.Expr)} {bss : List Statement} {md : MetaData Expression}
    (h : (.loop g m i bss md : Statement) = mapStmtTys f s0) :
    ∃ g0 m0 i0 bss0, s0 = .loop g0 m0 i0 bss0 md ∧ g = g0.map (mapExprTys f ·) ∧
      m = m0.map (mapExprTys f ·) ∧ i = i0.map (fun (l, e) => (l, mapExprTys f e)) ∧
      bss = mapStmtsTys f bss0 := by
  cases s0 with
  | cmd => rw [mapStmtTys_cmd] at h; cases h
  | block => rw [mapStmtTys_block] at h; cases h
  | ite => rw [mapStmtTys_ite] at h; cases h
  | loop g0 m0 i0 bss0 md0 =>
    rw [mapStmtTys_loop] at h
    obtain ⟨hg, hm, hi, hbss, rfl⟩ := Stmt.loop.inj h
    exact ⟨g0, m0, i0, bss0, rfl, hg, hm, hi, hbss⟩
  | exit => rw [mapStmtTys_exit] at h; cases h

/-- An exit statement that is the type-annotation image of a statement comes from the same
    exit statement. -/
theorem mapStmtTys_eq_exit {f : LMonoTy → LMonoTy} {s0 : Statement} {l : String}
    {md : MetaData Expression} (h : (.exit l md : Statement) = mapStmtTys f s0) :
    s0 = .exit l md := by
  cases s0 with
  | cmd => rw [mapStmtTys_cmd] at h; cases h
  | block => rw [mapStmtTys_block] at h; cases h
  | ite => rw [mapStmtTys_ite] at h; cases h
  | loop => rw [mapStmtTys_loop] at h; cases h
  | exit l0 md0 =>
    rw [mapStmtTys_exit] at h
    obtain ⟨rfl, rfl⟩ := Stmt.exit.inj h
    rfl

/-- The type-annotation image of a statement list is empty exactly when the list is. -/
theorem mapStmtsTys_eq_nil {f : LMonoTy → LMonoTy} {ss0 : List Statement}
    (h : ([] : List Statement) = mapStmtsTys f ss0) : ss0 = [] := by
  cases ss0 with
  | nil => rfl
  | cons s0 rest0 => rw [mapStmtsTys_cons] at h; cases h

/-- A nonempty list that is the type-annotation image of a statement list comes from a
    nonempty list, by the image of its head and its tail. -/
theorem mapStmtsTys_eq_cons {f : LMonoTy → LMonoTy} {ss0 : List Statement} {s : Statement}
    {rest : List Statement} (h : s :: rest = mapStmtsTys f ss0) :
    ∃ s0 rest0, ss0 = s0 :: rest0 ∧ s = mapStmtTys f s0 ∧ rest = mapStmtsTys f rest0 := by
  cases ss0 with
  | nil => rw [mapStmtsTys_nil] at h; cases h
  | cons s0 rest0 =>
    rw [mapStmtsTys_cons] at h
    obtain ⟨hs, hrest⟩ := List.cons.inj h
    exact ⟨s0, rest0, rfl, hs, hrest⟩

/-! ## Statements whose declared types are all ground -/

mutual

/-- If every type of a statement satisfies `p` and every type satisfies `q`, and `p` and `q`
    together give `r`, then every type of the statement satisfies `r`. -/
theorem Statement.AllDeclTys.and_imp {p q r : LTy → Prop} (h : ∀ ty, p ty → q ty → r ty) :
    ∀ s : Statement, Statement.AllDeclTys p s → Statement.AllDeclTys q s →
      Statement.AllDeclTys r s
  | .cmd (.cmd (.init _ ty _ _)), hp, hq => h ty hp hq
  | .cmd (.cmd (.set ..)), _, _ => trivial
  | .cmd (.cmd (.assert ..)), _, _ => trivial
  | .cmd (.cmd (.check ..)), _, _ => trivial
  | .cmd (.cmd (.assume ..)), _, _ => trivial
  | .cmd (.cmd (.cover ..)), _, _ => trivial
  | .cmd (.call ..), hp, hq => fun tys htys ty hty => h ty (hp tys htys ty hty)
      (hq tys htys ty hty)
  | .block _ body _, hp, hq => Statements.AllDeclTys.and_imp h body hp hq
  | .ite _ thenb elseb _, hp, hq =>
    ⟨Statements.AllDeclTys.and_imp h thenb hp.1 hq.1,
      Statements.AllDeclTys.and_imp h elseb hp.2 hq.2⟩
  | .loop _ _ _ body _, hp, hq => Statements.AllDeclTys.and_imp h body hp hq
  | .exit _ _, _, _ => trivial

/-- The list version of `Statement.AllDeclTys.and_imp`. -/
theorem Statements.AllDeclTys.and_imp {p q r : LTy → Prop} (h : ∀ ty, p ty → q ty → r ty) :
    ∀ ss : List Statement, Statements.AllDeclTys p ss → Statements.AllDeclTys q ss →
      Statements.AllDeclTys r ss
  | [], _, _ => trivial
  | s :: ss, hp, hq =>
    ⟨Statement.AllDeclTys.and_imp h s hp.1 hq.1, Statements.AllDeclTys.and_imp h ss hp.2 hq.2⟩

end

/-- Every declared type of a concatenation satisfies `p` when every one of each part does. -/
theorem Statements.AllDeclTys.append {p : LTy → Prop} :
    ∀ (a b : List Statement), Statements.AllDeclTys p a → Statements.AllDeclTys p b →
      Statements.AllDeclTys p (a ++ b)
  | [], _, _, hb => hb
  | _ :: a, b, ha, hb => ⟨ha.1, Statements.AllDeclTys.append a b ha.2 hb⟩

mutual

/-- If every declared type of a statement (`Statement.AllDeclTys`) satisfies `p`, so does every
    type in `Imperative.Stmt.initTypes` of it, nested blocks included. -/
theorem Statement.AllDeclTys.of_mem_initTypes {p : LTy → Prop} :
    ∀ s : Statement, Statement.AllDeclTys p s → ∀ ty ∈ Imperative.Stmt.initTypes s, p ty
  | .cmd (.cmd (.init _ ty' _ _)), hp, ty, hty => by
    simp only [Imperative.Stmt.initTypes, HasInitTypesImp.initTypes, CmdExt.initTypes,
      Cmd.initTypes, List.mem_singleton] at hty
    exact hty ▸ hp
  | .cmd (.cmd (.set ..)), _, ty, hty | .cmd (.cmd (.assert ..)), _, ty, hty
  | .cmd (.cmd (.check ..)), _, ty, hty
  | .cmd (.cmd (.assume ..)), _, ty, hty | .cmd (.cmd (.cover ..)), _, ty, hty => by
    simp only [Imperative.Stmt.initTypes, HasInitTypesImp.initTypes, CmdExt.initTypes,
      Cmd.initTypes, List.not_mem_nil] at hty
  | .cmd (.call ..), _, ty, hty => by
    simp only [Imperative.Stmt.initTypes, HasInitTypesImp.initTypes, CmdExt.initTypes,
      List.not_mem_nil] at hty
  | .block _ body _, hp, ty, hty => by
    simp only [Imperative.Stmt.initTypes] at hty
    exact Statements.AllDeclTys.of_mem_initTypes body hp ty hty
  | .ite _ thenb elseb _, hp, ty, hty => by
    simp only [Imperative.Stmt.initTypes, List.mem_append] at hty
    exact hty.elim (Statements.AllDeclTys.of_mem_initTypes thenb hp.1 ty)
      (Statements.AllDeclTys.of_mem_initTypes elseb hp.2 ty)
  | .loop _ _ _ body _, hp, ty, hty => by
    simp only [Imperative.Stmt.initTypes] at hty
    exact Statements.AllDeclTys.of_mem_initTypes body hp ty hty
  | .exit _ _, _, ty, hty => by
    simp only [Imperative.Stmt.initTypes, List.not_mem_nil] at hty

/-- The list version of `Statement.AllDeclTys.of_mem_initTypes`. -/
theorem Statements.AllDeclTys.of_mem_initTypes {p : LTy → Prop} :
    ∀ ss : List Statement, Statements.AllDeclTys p ss → ∀ ty ∈ Imperative.Block.initTypes ss, p ty
  | [], _, ty, hty => by
    simp only [Imperative.Block.initTypes, List.not_mem_nil] at hty
  | s :: ss, hp, ty, hty => by
    simp only [Imperative.Block.initTypes, List.mem_append] at hty
    exact hty.elim (Statement.AllDeclTys.of_mem_initTypes s hp.1 ty)
      (Statements.AllDeclTys.of_mem_initTypes ss hp.2 ty)

end

/-! ## No procedure call, one constructor at a time -/

/-- A list makes no call exactly when its head and its rest make none. -/
theorem noCalls_eq_cons (s : Statement) (rest : List Statement) :
    Statements.noCalls (s :: rest) = (Statement.noCalls s && Statements.noCalls rest) := by
  rw [Statements.noCalls, Imperative.Block.allSubstmts_cons]; rfl

/-- A block makes no call exactly when its body makes none. -/
theorem noCalls_eq_block (l : String) (ss : List Statement) (md : MetaData Expression) :
    Statement.noCalls (.block l ss md) = Statements.noCalls ss := by
  rw [Statement.noCalls, Imperative.Stmt.allSubstmts_block]; rfl

/-- A conditional makes no call exactly when neither arm makes one. -/
theorem noCalls_eq_ite (c : ExprOrNondet Expression) (ts es : List Statement)
    (md : MetaData Expression) :
    Statement.noCalls (.ite c ts es md) = (Statements.noCalls ts && Statements.noCalls es) := by
  rw [Statement.noCalls, Imperative.Stmt.allSubstmts_ite]; rfl

/-- A loop makes no call exactly when its body makes none. -/
theorem noCalls_eq_loop (g : ExprOrNondet Expression) (m : Option Expression.Expr)
    (invs : List (String × Expression.Expr)) (body : List Statement)
    (md : MetaData Expression) :
    Statement.noCalls (.loop g m invs body md) = Statements.noCalls body := by
  rw [Statement.noCalls, Imperative.Stmt.allSubstmts_loop]; rfl

/-- The empty statement list makes no procedure call. -/
theorem noCalls_nil : Statements.noCalls [] = true :=
  Imperative.Block.allSubstmts_nil _

/-- A list without calls has its head statement and its tail without calls. -/
theorem noCalls_cons {s : Statement} {rest : List Statement}
    (h : Statements.noCalls (s :: rest) = true) :
    Statement.noCalls s = true ∧ Statements.noCalls rest = true := by
  rwa [noCalls_eq_cons, Bool.and_eq_true] at h

/-- A statement of a list without calls makes no call. -/
theorem noCalls_of_mem {s : Statement} :
    ∀ {ss : List Statement}, Statements.noCalls ss = true → s ∈ ss → Statement.noCalls s = true
  | [], _, h => by cases h
  | _ :: _, hnc, h => by
    obtain ⟨h1, h2⟩ := noCalls_cons hnc
    rcases List.mem_cons.mp h with rfl | h
    · exact h1
    · exact noCalls_of_mem h2 h

/-- A statement without calls is a one-element list without calls. -/
theorem noCalls_singleton {s : Statement}
    (h : Statement.noCalls s = true) : Statements.noCalls [s] = true := by
  rw [noCalls_eq_cons, h, noCalls_nil, Bool.and_self]

/-- The body of a block without calls has none. -/
theorem noCalls_block {l : String} {ss : List Statement} {md : MetaData Expression}
    (h : Statement.noCalls (.block l ss md) = true) : Statements.noCalls ss = true := by
  rwa [noCalls_eq_block] at h

/-- Both arms of a conditional without calls have none. -/
theorem noCalls_ite {c : ExprOrNondet Expression} {ts es : List Statement}
    {md : MetaData Expression} (h : Statement.noCalls (.ite c ts es md) = true) :
    Statements.noCalls ts = true ∧ Statements.noCalls es = true := by
  rwa [noCalls_eq_ite, Bool.and_eq_true] at h

/-- The body of a loop without calls has none. -/
theorem noCalls_loop {g : ExprOrNondet Expression} {m : Option Expression.Expr}
    {invs : List (String × Expression.Expr)} {body : List Statement}
    {md : MetaData Expression} (h : Statement.noCalls (.loop g m invs body md) = true) :
    Statements.noCalls body = true := by
  rwa [noCalls_eq_loop] at h

/-- Mapping type annotations keeps a list without calls without calls. -/
theorem noCalls_mapStmtsTys (f : LMonoTy → LMonoTy) (ss : List Statement) :
    Statements.noCalls (mapStmtsTys f ss) = Statements.noCalls ss := by
  induction ss using Block.mapExpr.induct
    (motive1 := fun s => Statement.noCalls (mapStmtTys f s) = Statement.noCalls s) with
  | case1 c =>
    rw [mapStmtTys_cmd]
    rcases c with (_ | _ | ⟨_ | _ | _⟩) | _ <;>
      simp only [Statement.noCalls, Imperative.Stmt.allSubstmts_cmd, mapCmdTys, mapCmdWith] <;>
      rfl
  | _ =>
    simp_all only [mapStmtTys_block, mapStmtTys_ite, mapStmtTys_loop, mapStmtTys_exit,
      mapStmtsTys_nil, mapStmtsTys_cons, noCalls_eq_block, noCalls_eq_ite,
      noCalls_eq_loop, noCalls_eq_cons]

/-- Mapping type annotations keeps a list without `assert` without `assert`. -/
theorem noAsserts_mapStmtsTys (f : LMonoTy → LMonoTy) (ss : List Statement) :
    Block.noAsserts (mapStmtsTys f ss) = Block.noAsserts ss := by
  unfold Block.noAsserts mapStmtsTys
  rw [Block.allCmds_mapExpr]
  congr 1
  funext c
  rcases c with ((_ | _ | ⟨k, _, _, _⟩) | _) <;> (try cases k) <;> rfl

/-- A command statement without calls carries a base command. -/
theorem exists_baseCmd_of_noCalls {c : Command} (h : Statement.noCalls (.cmd c) = true) :
    ∃ c' : Imperative.Cmd Expression, c = .cmd c' := by
  cases c with
  | cmd c' => exact ⟨c', rfl⟩
  | call n _ args md =>
    rw [Statement.noCalls, Imperative.Stmt.allSubstmts_cmd] at h; cases h

mutual
/-- A statement without calls meets `Statement.AllDeclTys p` when every type it declares a
    variable at (`Imperative.Stmt.declaredTypes`) satisfies `p`. -/
theorem Statement.AllDeclTys.of_declaredTypes {p : LTy → Prop} :
    ∀ s : Statement, Statement.noCalls s = true →
      (∀ q ∈ Imperative.Stmt.declaredTypes s, p q.2) → Statement.AllDeclTys p s
  | .cmd (.cmd (.init x ty e md)), _, h => h (x, ty) (by
      simp [Imperative.Stmt.declaredTypes, HasTypedVarsImp.typedDefinedVars,
        CmdExt.typedDefinedVars, Cmd.typedDefinedVars])
  | .cmd (.cmd (.set ..)), _, _ | .cmd (.cmd (.assert ..)), _, _ | .cmd (.cmd (.check ..)), _, _
  | .cmd (.cmd (.assume ..)), _, _ | .cmd (.cmd (.cover ..)), _, _ => trivial
  | .cmd (.call ..), hnc, _ => by
    obtain ⟨_, h⟩ := exists_baseCmd_of_noCalls hnc
    cases h
  | .block _ body _, hnc, h => Statements.AllDeclTys.of_declaredTypes body (noCalls_block hnc) h
  | .ite _ ts es _, hnc, h =>
    ⟨Statements.AllDeclTys.of_declaredTypes ts (noCalls_ite hnc).1
      fun q hq => h q (List.mem_append_left _ hq),
     Statements.AllDeclTys.of_declaredTypes es (noCalls_ite hnc).2
      fun q hq => h q (List.mem_append_right _ hq)⟩
  | .loop _ _ _ body _, hnc, h =>
    Statements.AllDeclTys.of_declaredTypes body (noCalls_loop hnc) h
  | .exit _ _, _, _ => trivial

/-- A call-free statement list meets `Statements.AllDeclTys p` when every type it declares a
    variable at satisfies `p`. -/
theorem Statements.AllDeclTys.of_declaredTypes {p : LTy → Prop} :
    ∀ ss : List Statement, Statements.noCalls ss = true →
      (∀ q ∈ Imperative.Block.declaredTypes ss, p q.2) → Statements.AllDeclTys p ss
  | [], _, _ => trivial
  | s :: ss, hnc, h =>
    ⟨Statement.AllDeclTys.of_declaredTypes s (noCalls_cons hnc).1
      fun q hq => h q (List.mem_append_left _ hq),
     Statements.AllDeclTys.of_declaredTypes ss (noCalls_cons hnc).2
      fun q hq => h q (List.mem_append_right _ hq)⟩
end

/-- Rewriting each `inArg` expression keeps the left-hand-side ids. -/
theorem CallArg.getLhs_map_congr (g : Expression.Expr → Expression.Expr)
    (args : List (CallArg Expression)) :
    CallArg.getLhs (args.map (CallArg.mapInput g)) = CallArg.getLhs args := by
  simp only [CallArg.getLhs, List.filterMap_map]
  congr 1
  funext a
  cases a <;> rfl

/-- Mapping call-argument types maps the call's input expressions. -/
theorem CallArg.getInputExprs_map_types (f : LMonoTy → LMonoTy)
    (args : List (CallArg Expression)) :
    CallArg.getInputExprs (args.map (CallArg.mapInput (mapExprTys f)))
      = (CallArg.getInputExprs args).map (mapExprTys f) := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | inArg e =>
      simp only [List.map_cons, CallArg.mapInput, CallArg.getInputExprs_cons_inArg, ih]
    | inoutArg id =>
      simp only [List.map_cons, CallArg.mapInput, CallArg.getInputExprs_cons_inoutArg, ih]
      simp [mapExprTys, LocShape.mapChildren_identifier]
    | outArg id =>
      simp only [List.map_cons, CallArg.mapInput, CallArg.getInputExprs_cons_outArg, ih]

/-- Rewriting each `inArg` expression keeps the number of call inputs. -/
theorem CallArg.getInputExprs_length_map_mapInput (g : Expression.Expr → Expression.Expr)
    (args : List (CallArg Expression)) :
    (CallArg.getInputExprs (args.map (CallArg.mapInput g))).length
      = (CallArg.getInputExprs args).length := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    cases a <;>
      simp only [List.map_cons, CallArg.mapInput, CallArg.getInputExprs_cons_inArg,
        CallArg.getInputExprs_cons_inoutArg, CallArg.getInputExprs_cons_outArg,
        List.length_cons, ih]

/-- Rewriting each `inArg` expression rewrites the arguments passed for the input formals. -/
theorem CallArg.inputArgs_map_mapInput (g : Expression.Expr → Expression.Expr)
    (args : List (CallArg Expression)) :
    CallArg.inputArgs (args.map (CallArg.mapInput g))
      = (CallArg.inputArgs args).map (CallArg.mapInput g) := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    cases a <;>
      simp only [List.map_cons, CallArg.mapInput, CallArg.inputArgs, List.filter_cons] at ih ⊢ <;>
      simp only [ite_true, ite_false, Bool.false_eq_true, List.map_cons, CallArg.mapInput, ih]

/-- Rewriting each `inArg` expression rewrites the arguments passed for the output formals. -/
theorem CallArg.resultArgs_map_mapInput (g : Expression.Expr → Expression.Expr)
    (args : List (CallArg Expression)) :
    CallArg.resultArgs (args.map (CallArg.mapInput g))
      = (CallArg.resultArgs args).map (CallArg.mapInput g) := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    cases a <;>
      simp only [List.map_cons, CallArg.mapInput, CallArg.resultArgs, List.filter_cons] at ih ⊢ <;>
      simp only [ite_true, ite_false, Bool.false_eq_true, List.map_cons, CallArg.mapInput, ih]

/-- Replacing a call's `in` expressions changes only `inArg` expressions: the result agrees with
    the original once every `inArg` expression is rewritten to one constant. -/
theorem CallArg.replaceInArgs_map_mapInput_const (e0 : Expression.Expr)
    (args : List (CallArg Expression)) (es : List Expression.Expr) :
    (CallArg.replaceInArgs args es).map (CallArg.mapInput fun _ => e0)
      = args.map (CallArg.mapInput fun _ => e0) := by
  rw [CallArg.replaceInArgs]
  induction args generalizing es with
  | nil => rfl
  | cons a rest ih =>
    cases a <;> cases es <;>
      simp only [CallArg.replaceInArgs.go, List.map_cons, CallArg.mapInput, ih]

/-- Rewriting `inArg` expressions and then rewriting them all to a constant is rewriting them all
    to that constant. -/
theorem CallArg.map_mapInput_const (g : Expression.Expr → Expression.Expr) (e0 : Expression.Expr)
    (args : List (CallArg Expression)) :
    (args.map (CallArg.mapInput g)).map (CallArg.mapInput fun _ => e0)
      = args.map (CallArg.mapInput fun _ => e0) := by
  rw [List.map_map]
  congr 1
  funext a
  cases a <;> rfl

/-- Each call input is either an unannotated variable or satisfies the argument annotation check. -/
theorem CallArg.getInputExprs_annotations {A : LMonoTy → Bool}
    (args : List (CallArg Expression))
    (h : args.all fun
      | .inArg e => allExprTys A e
      | .inoutArg _ => true
      | .outArg _ => true) :
    ∀ e ∈ CallArg.getInputExprs args,
      (∃ m x, e = LExpr.read m x none) ∨ allExprTys A e = true := by
  induction args with
  | nil =>
    intro e he
    simp [CallArg.getInputExprs, Calls.getInputExprs] at he
  | cons a rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases a with
    | inArg e0 =>
      intro e he
      simp only [CallArg.getInputExprs, Calls.getInputExprs, List.filterMap_cons, List.mem_cons]
        at he
      rcases he with rfl | he
      · exact Or.inr h.1
      · exact ih h.2 e he
    | inoutArg x =>
      intro e he
      simp only [CallArg.getInputExprs, Calls.getInputExprs, List.filterMap_cons, List.mem_cons]
        at he
      rcases he with rfl | he
      · exact Or.inl ⟨Core.coreLoc, x, rfl⟩
      · exact ih h.2 e he
    | outArg x =>
      intro e he
      simp only [CallArg.getInputExprs, Calls.getInputExprs, List.filterMap_cons] at he
      exact ih h.2 e he

/-- Mapping expressions and types over a command keeps the variables it modifies. -/
theorem Command.modifiedVars_mapCmdWith (fe : Expression.Expr → Expression.Expr)
    (ft : LMonoTy → LMonoTy) (c : Command) :
    Command.modifiedVars (mapCmdWith fe ft c) = Command.modifiedVars c := by
  cases c with
  | cmd cc =>
    cases cc <;> simp [mapCmdWith, Command.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars]
  | call pname tyArgs args md =>
    simp only [mapCmdWith, Command.modifiedVars]
    exact CallArg.getLhs_map_congr fe args

/-- Mapping expressions and types over a command keeps the variables it defines. -/
theorem Command.definedVars_mapCmdWith (fe : Expression.Expr → Expression.Expr)
    (ft : LMonoTy → LMonoTy) (c : Command) :
    Command.definedVars (mapCmdWith fe ft c) = Command.definedVars c := by
  cases c with
  | cmd cc =>
    cases cc <;> simp [mapCmdWith, Command.definedVars, CmdExt.definedVars, Cmd.definedVars]
  | call pname args md => simp [mapCmdWith, Command.definedVars, CmdExt.definedVars]

/-- Mapping expressions and types over a command keeps the procedure names it calls. -/
theorem CmdExt.calledProcedureNames_mapCmdWith (fe : Expression.Expr → Expression.Expr)
    (ft : LMonoTy → LMonoTy) (c : Command) :
    CmdExt.calledProcedureNames (mapCmdWith fe ft c) = CmdExt.calledProcedureNames c := by
  cases c with
  | cmd cc => cases cc <;> simp [mapCmdWith]
  | call pname args md => simp [mapCmdWith]

/-- Mapping expressions and types over a statement list keeps the variables it modifies. -/
theorem Block.modifiedVars_mapExpr_mapCmdWith (fe : Expression.Expr → Expression.Expr)
    (ft : LMonoTy → LMonoTy) (ss : List Statement) :
    Block.modifiedVars (Block.mapExpr fe (mapCmdWith fe ft) ss) = Block.modifiedVars ss := by
  induction ss using Block.mapExpr.induct (motive1 := fun s =>
      Stmt.modifiedVars (Stmt.mapExpr fe (mapCmdWith fe ft) s) = Stmt.modifiedVars s) with
  | case1 c =>
    simp only [Stmt.mapExpr, Stmt.modifiedVars]
    exact Command.modifiedVars_mapCmdWith fe ft c
  | _ => simp_all only [Stmt.mapExpr, Block.mapExpr, Stmt.modifiedVars, Block.modifiedVars]

/-- Mapping expressions and types over a statement list keeps the variables it defines. -/
theorem Block.definedVars_mapExpr_mapCmdWith (fe : Expression.Expr → Expression.Expr)
    (ft : LMonoTy → LMonoTy) (ss : List Statement) :
    ∀ b, Block.definedVars (Block.mapExpr fe (mapCmdWith fe ft) ss) b =
      Block.definedVars ss b := by
  induction ss using Block.mapExpr.induct (motive1 := fun s =>
      ∀ b, Stmt.definedVars (Stmt.mapExpr fe (mapCmdWith fe ft) s) b =
        Stmt.definedVars s b) with
  | case1 c =>
    simp only [Stmt.mapExpr, Stmt.definedVars]
    exact Command.definedVars_mapCmdWith fe ft c
  | _ => simp_all only [Stmt.mapExpr, Block.mapExpr, Stmt.definedVars, Block.definedVars,
      implies_true]

/-- Mapping expressions and types over a statement list keeps the procedure names it calls. -/
theorem Block.calledProcedureNames_mapExpr_mapCmdWith (fe : Expression.Expr → Expression.Expr)
    (ft : LMonoTy → LMonoTy) (ss : List Statement) :
    Statements.calledProcedureNames (Block.mapExpr fe (mapCmdWith fe ft) ss) =
      Statements.calledProcedureNames ss := by
  induction ss using Block.mapExpr.induct (motive1 := fun s =>
      Statement.calledProcedureNames (Stmt.mapExpr fe (mapCmdWith fe ft) s) =
        Statement.calledProcedureNames s) <;>
    simp_all only [Stmt.mapExpr, Block.mapExpr, Statement.calledProcedureNames_cmd,
      Statement.calledProcedureNames_block, Statement.calledProcedureNames_ite,
      Statement.calledProcedureNames_loop, Statements.calledProcedureNames_cons,
      CmdExt.calledProcedureNames_mapCmdWith]

/-- Rewriting command type annotations preserves the variables the command modifies. -/
theorem Command.modifiedVars_mapCmdTys (f : LMonoTy → LMonoTy) (c : Command) :
    Command.modifiedVars (mapCmdTys f c) = Command.modifiedVars c :=
  Command.modifiedVars_mapCmdWith _ _ c

/-- Rewriting command type annotations preserves the variables the command defines. -/
theorem Command.definedVars_mapCmdTys (f : LMonoTy → LMonoTy) (c : Command) :
    Command.definedVars (mapCmdTys f c) = Command.definedVars c :=
  Command.definedVars_mapCmdWith _ _ c

/-- Rewriting command type annotations preserves the procedure names the command calls. -/
theorem CmdExt.calledProcedureNames_mapCmdTys (f : LMonoTy → LMonoTy) (c : Command) :
    CmdExt.calledProcedureNames (mapCmdTys f c) = CmdExt.calledProcedureNames c :=
  CmdExt.calledProcedureNames_mapCmdWith _ _ c

/-- Rewriting statement-list type annotations preserves the called procedure names. -/
theorem mapStmtsTys_calledProcedureNames (f : LMonoTy → LMonoTy) (ss : List Statement) :
    Statements.calledProcedureNames (mapStmtsTys f ss) = Statements.calledProcedureNames ss :=
  Block.calledProcedureNames_mapExpr_mapCmdWith _ _ ss

/-- Rewriting statement-list type annotations preserves the modified variables. -/
theorem mapStmtsTys_modifiedVars (f : LMonoTy → LMonoTy) (ss : List Statement) :
    Block.modifiedVars (mapStmtsTys f ss) = Block.modifiedVars ss :=
  Block.modifiedVars_mapExpr_mapCmdWith _ _ ss

/-- Rewriting statement-list type annotations preserves the defined variables. -/
theorem mapStmtsTys_definedVars (f : LMonoTy → LMonoTy) (ss : List Statement) :
    ∀ b, Block.definedVars (mapStmtsTys f ss) b = Block.definedVars ss b :=
  Block.definedVars_mapExpr_mapCmdWith _ _ ss

/-- Rewriting statement-list type annotations preserves the `exit` targets. -/
theorem mapStmtsTys_labels (f : LMonoTy → LMonoTy) (ss : List Statement) :
    Block.labels (mapStmtsTys f ss) = Block.labels ss :=
  Block.labels_mapExpr _ _ ss

/-- Mapping a function that fixes every type over the type arguments of a call changes nothing. -/
private theorem mapTyArgs_fix (f : LMonoTy → LMonoTy) (hf : ∀ t, f t = t)
    (tyArgs : Option (List LTy)) :
    tyArgs.map (·.map (mapLTyTys f)) = tyArgs := by
  cases tyArgs with
  | none => rfl
  | some tys =>
    refine congrArg some (List.map_id'' (fun ty => ?_) tys)
    cases ty
    simp only [mapLTyTys, hf]

/-- Mapping functions that fix every expression and every type over a command changes
    nothing. -/
theorem mapCmdWith_id (fe : Expression.Expr → Expression.Expr) (ft : LMonoTy → LMonoTy)
    (hfe : ∀ e, fe e = e) (hft : ∀ t, ft t = t) (c : Command) : mapCmdWith fe ft c = c := by
  cases c with
  | cmd cc =>
    cases cc with
    | init x ty e md =>
      cases ty
      simp only [mapCmdWith, mapLTyTys, hft, ExprOrNondet.map_id fe hfe]
    | set x e md => simp only [mapCmdWith, ExprOrNondet.map_id fe hfe]
    | assert l b md => simp only [mapCmdWith, hfe]
    | check l b md => simp only [mapCmdWith, hfe]
    | assume l b md => simp only [mapCmdWith, hfe]
    | cover l b md => simp only [mapCmdWith, hfe]
  | call pname tyArgs args md =>
    simp only [mapCmdWith]
    congr 1
    · exact mapTyArgs_fix ft hft tyArgs
    · refine List.map_id'' (fun a => ?_) args
      cases a <;> simp [CallArg.mapInput, hfe]

/-- Mapping functions that fix every expression and every type over a statement list changes
    nothing. -/
theorem Block.mapExpr_mapCmdWith_id (fe : Expression.Expr → Expression.Expr)
    (ft : LMonoTy → LMonoTy) (hfe : ∀ e, fe e = e) (hft : ∀ t, ft t = t)
    (ss : List Statement) : Block.mapExpr fe (mapCmdWith fe ft) ss = ss := by
  have hid : fe = id := funext hfe
  subst hid
  induction ss using Block.mapExpr.induct (motive1 := fun s =>
      Stmt.mapExpr id (mapCmdWith id ft) s = s) <;>
    simp_all [Stmt.mapExpr, Block.mapExpr, mapCmdWith_id id ft hfe hft]

/-- The expression of a deterministic initialization is among the command's read expressions. -/
theorem Statement.mem_cmdExprs_init_det {x : Expression.Ident} {ty : Expression.Ty}
    {e : Expression.Expr} {md : MetaData Expression} :
    e ∈ Statement.cmdExprs (.cmd (.init x ty (.det e) md)) := by
  simp only [Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList, List.mem_singleton]

/-- The expression of a deterministic assignment is among the command's read expressions. -/
theorem Statement.mem_cmdExprs_set_det {x : Expression.Ident} {e : Expression.Expr}
    {md : MetaData Expression} :
    e ∈ Statement.cmdExprs (.cmd (.set x (.det e) md)) := by
  simp only [Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList, List.mem_singleton]

/-- The condition of an assertion is among the command's read expressions. -/
theorem Statement.mem_cmdExprs_assert {l : String} {e : Expression.Expr}
    {md : MetaData Expression} : e ∈ Statement.cmdExprs (.cmd (.assert l e md)) := by
  simp only [Statement.cmdExprs, Cmd.readExprs, List.mem_singleton]

/-- The condition of a check is among the command's read expressions. -/
theorem Statement.mem_cmdExprs_check {l : String} {e : Expression.Expr}
    {md : MetaData Expression} : e ∈ Statement.cmdExprs (.cmd (.check l e md)) := by
  simp only [Statement.cmdExprs, Cmd.readExprs, List.mem_singleton]

/-- The condition of an assumption is among the command's read expressions. -/
theorem Statement.mem_cmdExprs_assume {l : String} {e : Expression.Expr}
    {md : MetaData Expression} : e ∈ Statement.cmdExprs (.cmd (.assume l e md)) := by
  simp only [Statement.cmdExprs, Cmd.readExprs, List.mem_singleton]

/-- The condition of a cover is among the command's read expressions. -/
theorem Statement.mem_cmdExprs_cover {l : String} {e : Expression.Expr}
    {md : MetaData Expression} : e ∈ Statement.cmdExprs (.cmd (.cover l e md)) := by
  simp only [Statement.cmdExprs, Cmd.readExprs, List.mem_singleton]

section CollectStructure

variable {β : Type} (fe : Expression.Expr → List β) (ft : LMonoTy → List β)

/-- A command statement collects what its command collects. -/
theorem stmtCollect_cmd (c : Command) : stmtCollect fe ft (.cmd c) = cmdCollect fe ft c := by
  simp only [stmtCollect, stmtOwnCollect, List.append_nil]

/-- When `ft` collects nothing, a command collects only from the expressions it reads. -/
theorem cmdCollect_of_ft_nil (c : Command) :
    cmdCollect fe (fun _ => []) c = (Statement.cmdExprs c).flatMap fe := by
  have hnil : (CmdExt.initTypes c).flatMap
      (fun ty => (fun _ : LMonoTy => ([] : List β)) ty.toMonoTypeUnsafe) = [] :=
    List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
  have hnilTy : (Statement.cmdTyArgs c).flatMap
      (fun ty => (fun _ : LMonoTy => ([] : List β)) ty.toMonoTypeUnsafe) = [] :=
    List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
  simp only [cmdCollect, hnil, hnilTy, List.nil_append]

/-- A block collects what its body collects. -/
theorem stmtCollect_block (l : String) (bss : List Statement) (md : MetaData Expression) :
    stmtCollect fe ft (.block l bss md) = stmtsCollect fe ft bss := by
  simp only [stmtCollect, stmtOwnCollect, List.nil_append]

/-- A conditional collects from its guard and both branches. -/
theorem stmtCollect_ite (cond : ExprOrNondet Expression) (tss ess : List Statement)
    (md : MetaData Expression) :
    stmtCollect fe ft (.ite cond tss ess md) =
      cond.toList.flatMap fe ++ (stmtsCollect fe ft tss ++ stmtsCollect fe ft ess) := by
  simp only [stmtCollect, stmtOwnCollect]

/-- A loop collects from its guard, measure, invariants and body. -/
theorem stmtCollect_loop (g : ExprOrNondet Expression) (m : Option Expression.Expr)
    (i : List (String × Expression.Expr)) (body : List Statement) (md : MetaData Expression) :
    stmtCollect fe ft (.loop g m i body md) =
      (Statement.loopExprs g m i).flatMap fe ++ stmtsCollect fe ft body := by
  simp only [stmtCollect, stmtOwnCollect]

/-- The empty statement list collects nothing. -/
theorem stmtsCollect_nil : stmtsCollect fe ft [] = [] := by
  simp only [stmtsCollect]

/-- A statement list collects what its first statement and the rest collect. -/
theorem stmtsCollect_cons (s : Statement) (ss : List Statement) :
    stmtsCollect fe ft (s :: ss) = stmtCollect fe ft s ++ stmtsCollect fe ft ss := by
  simp only [stmtsCollect]

/-- What `fe` and `ft` collect from a concatenation is what they collect from its parts. -/
theorem stmtsCollect_append :
    ∀ a b : List Statement,
      stmtsCollect fe ft (a ++ b) = stmtsCollect fe ft a ++ stmtsCollect fe ft b
  | [], _ => rfl
  | s :: a, b => by
    simp only [List.cons_append, stmtsCollect_cons, stmtsCollect_append a b, List.append_assoc]

/-- Collecting with collectors followed by `h` collects what the collectors collect, followed
    by `h`, from a command. -/
theorem cmdCollect_flatMap {γ : Type} (h : β → List γ) (c : Command) :
    cmdCollect (fun e => (fe e).flatMap h) (fun t => (ft t).flatMap h) c =
      (cmdCollect fe ft c).flatMap h := by
  simp only [cmdCollect, List.flatMap_append, List.flatMap_assoc]

mutual
/-- Collecting with collectors followed by `h` collects what the collectors collect, followed
    by `h`, from a statement. -/
theorem stmtCollect_flatMap {γ : Type} (h : β → List γ) (s : Statement) :
    stmtCollect (fun e => (fe e).flatMap h) (fun t => (ft t).flatMap h) s =
      (stmtCollect fe ft s).flatMap h := by
  match s with
  | .cmd c => simp only [stmtCollect_cmd, cmdCollect_flatMap]
  | .block _ bss _ =>
    simp only [stmtCollect, stmtOwnCollect, stmtsCollect_flatMap h bss, List.nil_append]
  | .ite c tss ess _ =>
    simp only [stmtCollect, stmtOwnCollect, stmtsCollect_flatMap h tss,
      stmtsCollect_flatMap h ess, List.flatMap_append, List.flatMap_assoc]
  | .loop g m i bss _ =>
    simp only [stmtCollect, stmtOwnCollect, stmtsCollect_flatMap h bss, List.flatMap_append,
      List.flatMap_assoc]
  | .exit _ _ => simp only [stmtCollect, stmtOwnCollect, List.flatMap_nil,
      List.append_nil]
/-- Collecting with collectors followed by `h` collects what the collectors collect, followed
    by `h`, from a statement list. -/
theorem stmtsCollect_flatMap {γ : Type} (h : β → List γ) (ss : List Statement) :
    stmtsCollect (fun e => (fe e).flatMap h) (fun t => (ft t).flatMap h) ss =
      (stmtsCollect fe ft ss).flatMap h := by
  match ss with
  | [] => simp only [stmtsCollect_nil, List.flatMap_nil]
  | s :: rest =>
    simp only [stmtsCollect_cons, stmtCollect_flatMap h s, stmtsCollect_flatMap h rest,
      List.flatMap_append]
end

end CollectStructure

section CollectCmds

variable {β : Type} (ft : LMonoTy → List β)

/-- A function that always returns the empty list collects nothing from any list. -/
theorem flatMap_const_nil {α : Type} (l : List α) :
    l.flatMap (fun _ => ([] : List β)) = [] :=
  List.flatMap_eq_nil_iff.mpr fun _ _ => rfl

mutual
/-- When the expression collector returns nothing, a statement collects exactly what its commands
    collect. -/
theorem stmtCollect_noExprs_eq_cmds (s : Statement) :
    stmtCollect (fun _ => []) ft s = (stmtCmds s).flatMap (cmdCollect (fun _ => []) ft) := by
  match s with
  | .cmd c =>
    simp only [stmtCollect_cmd, stmtCmds, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  | .block _ bss _ =>
    simp only [stmtCollect_block, stmtCmds, stmtsCollect_noExprs_eq_cmds bss]
  | .ite _ tss ess _ =>
    simp only [stmtCollect_ite, stmtCmds, stmtsCollect_noExprs_eq_cmds tss,
      stmtsCollect_noExprs_eq_cmds ess, List.flatMap_append, flatMap_const_nil,
      List.nil_append]
  | .loop _ _ _ body _ =>
    simp only [stmtCollect_loop, stmtCmds, stmtsCollect_noExprs_eq_cmds body,
      flatMap_const_nil, List.nil_append]
  | .exit _ _ =>
    simp only [stmtCollect, stmtOwnCollect, stmtCmds, List.flatMap_nil, List.append_nil]
/-- When the expression collector returns nothing, a statement list collects exactly what its
    commands collect. -/
theorem stmtsCollect_noExprs_eq_cmds (ss : List Statement) :
    stmtsCollect (fun _ => []) ft ss = (stmtsCmds ss).flatMap (cmdCollect (fun _ => []) ft) := by
  match ss with
  | [] => simp only [stmtsCollect_nil, stmtsCmds, List.flatMap_nil]
  | s :: rest =>
    simp only [stmtsCollect_cons, stmtsCmds, stmtCollect_noExprs_eq_cmds s,
      stmtsCollect_noExprs_eq_cmds rest, List.flatMap_append]
end

end CollectCmds

section DeclTysOfCollect

variable {β : Type} {fe : Expression.Expr → List β} {ft : LMonoTy → List β} {Q : β → Prop}
  {p : LTy → Prop}

mutual
/-- If everything a collector gathers (`ft` from types, `fe` from expressions) from a statement
    satisfies `Q`, and `Q` on what `ft` collects from a type implies `p` of that type, then every
    declared type of the statement satisfies `p`. -/
theorem Statement.AllDeclTys.of_stmtCollect
    (hp : ∀ ty, (∀ v ∈ ft ty.toMonoTypeUnsafe, Q v) → p ty) :
    ∀ s : Statement, (∀ v ∈ stmtCollect fe ft s, Q v) → Statement.AllDeclTys p s
  | .cmd (.cmd (.init _ ty _ _)), h => by
    apply hp ty
    intro v hv
    apply h v
    simp only [stmtCollect_cmd, cmdCollect, List.mem_append, List.mem_flatMap,
      CmdExt.initTypes, Cmd.initTypes, List.mem_singleton]
    exact Or.inl (Or.inl ⟨ty, rfl, hv⟩)
  | .cmd (.cmd (.set ..)), _ | .cmd (.cmd (.assert ..)), _ | .cmd (.cmd (.check ..)), _
  | .cmd (.cmd (.assume ..)), _ | .cmd (.cmd (.cover ..)), _ => trivial
  | .cmd (.call _ tyArgs _ _), h => by
    intro tys htys ty hty
    apply hp ty
    intro v hv
    apply h v
    simp only [stmtCollect_cmd, cmdCollect, List.mem_append, List.mem_flatMap,
      Statement.cmdTyArgs, htys, Option.getD_some]
    exact Or.inl (Or.inr ⟨ty, hty, hv⟩)
  | .block _ body _, h => by
    rw [stmtCollect_block] at h
    exact Statements.AllDeclTys.of_stmtCollect hp body h
  | .ite _ thenb elseb _, h => by
    rw [stmtCollect_ite] at h
    exact ⟨Statements.AllDeclTys.of_stmtCollect hp thenb
        (fun v hv => h v (List.mem_append_right _ (List.mem_append_left _ hv))),
      Statements.AllDeclTys.of_stmtCollect hp elseb
        (fun v hv => h v (List.mem_append_right _ (List.mem_append_right _ hv)))⟩
  | .loop _ _ _ body _, h => by
    rw [stmtCollect_loop] at h
    exact Statements.AllDeclTys.of_stmtCollect hp body
      (fun v hv => h v (List.mem_append_right _ hv))
  | .exit _ _, _ => trivial

/-- The list version of `Statement.AllDeclTys.of_stmtCollect`. -/
theorem Statements.AllDeclTys.of_stmtCollect
    (hp : ∀ ty, (∀ v ∈ ft ty.toMonoTypeUnsafe, Q v) → p ty) :
    ∀ ss : List Statement, (∀ v ∈ stmtsCollect fe ft ss, Q v) →
      Statements.AllDeclTys p ss
  | [], _ => trivial
  | s :: ss, h => by
    rw [stmtsCollect_cons] at h
    exact ⟨Statement.AllDeclTys.of_stmtCollect hp s
        (fun v hv => h v (List.mem_append_left _ hv)),
      Statements.AllDeclTys.of_stmtCollect hp ss
        (fun v hv => h v (List.mem_append_right _ hv))⟩

end

end DeclTysOfCollect

/-- The variables the commands `cs`, as statements, define. -/
theorem Block.definedVars_map_cmd :
    ∀ cs : List Command, Block.definedVars (P := Expression) (cs.map .cmd) false =
      cs.flatMap CmdExt.definedVars
  | [] => rfl
  | c :: cs => by
    rw [List.map_cons, Block.definedVars, Block.definedVars_map_cmd cs, List.flatMap_cons]
    cases c <;> rfl

/-- A list of commands defines the same variables whether or not scoped definitions are
    excluded. -/
theorem Block.definedVars_map_cmd_flag (cs : List Command) (b : Bool) :
    Block.definedVars (P := Expression) (cs.map .cmd) b =
      Block.definedVars (P := Expression) (cs.map .cmd) false := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, Block.definedVars, ih]; rfl

/-- The name an `init` of a list declares is among the list's definitions. -/
theorem Block.mem_definedVars_map_cmd_of_init {cs : List Command} {t : Expression.Ident}
    {ty : Expression.Ty} {e : ExprOrNondet Expression} {md : Imperative.MetaData Expression}
    (h : CmdExt.cmd (Cmd.init t ty e md) ∈ cs) (b : Bool) :
    t ∈ Block.definedVars (P := Expression) (cs.map .cmd) b := by
  rw [Block.definedVars_map_cmd_flag, Block.definedVars_map_cmd]
  exact List.mem_flatMap.2 ⟨_, h, by simp [CmdExt.definedVars, Cmd.definedVars]⟩

/-- A type a list of commands declares is the type of one of its `init`s. -/
theorem Block.mem_initTypes_map_cmd {ty : Expression.Ty} :
    ∀ {cs : List Command},
      ty ∈ Block.initTypes (P := Expression) (C := Command) (cs.map .cmd) →
      ∃ t e md, CmdExt.cmd (Cmd.init t ty e md) ∈ cs
  | [], h => by simp [Block.initTypes] at h
  | c :: cs, h => by
    simp only [List.map_cons, Block.initTypes, Stmt.initTypes, List.mem_append] at h
    rcases h with h | h
    · cases c with
      | cmd c =>
        cases c with
        | init t ty' e md =>
          simp only [HasInitTypesImp.initTypes, CmdExt.initTypes, Cmd.initTypes, List.mem_cons,
            List.not_mem_nil, or_false] at h
          subst h
          exact ⟨t, e, md, List.mem_cons_self ..⟩
        | _ => simp [HasInitTypesImp.initTypes, CmdExt.initTypes, Cmd.initTypes] at h
      | call => simp [HasInitTypesImp.initTypes, CmdExt.initTypes] at h
    · obtain ⟨t, e, md, hm⟩ := Block.mem_initTypes_map_cmd h
      exact ⟨t, e, md, List.mem_cons_of_mem _ hm⟩

/-- The names a statement defines in its scope are those it gives typed definitions. -/
theorem Stmt.definedVars_true_eq_typed (s : Statement) :
    Stmt.definedVars (P := Expression) s Bool.true =
      (Stmt.typedDefinedVars (P := Expression) (C := Command) s).map Prod.fst := by
  match s with
  | .cmd (.cmd (.init ..)) | .cmd (.cmd (.set ..)) | .cmd (.cmd (.assert ..))
  | .cmd (.cmd (.check ..))
  | .cmd (.cmd (.assume ..)) | .cmd (.cmd (.cover ..)) | .cmd (.call ..) =>
    simp [Stmt.definedVars, Stmt.typedDefinedVars, HasVarsImp.definedVars,
      HasTypedVarsImp.typedDefinedVars, CmdExt.definedVars, CmdExt.typedDefinedVars,
      Cmd.definedVars, Cmd.typedDefinedVars]
  | .block .. | .ite .. | .loop .. | .exit .. =>
    simp [Stmt.definedVars, Stmt.typedDefinedVars]

/-- An assertion or assumption reading defined names and referring to declared operators is
    def-use well formed. -/
theorem Statement.defUseWellFormed_check {D df : Expression.Ident → Bool} {e : Expression.Expr}
    (hr : ∀ x ∈ HasFvars.getFvars (P := Expression) e, D x = Bool.true)
    (ho : ∀ o ∈ HasOps.getOps (P := Expression) e, df o = Bool.true) (l : String)
    (md : Imperative.MetaData Expression) :
    Stmt.defUseWellFormed D df (.cmd (CmdExt.cmd (Cmd.assert l e md)) : Statement) = Bool.true ∧
    Stmt.defUseWellFormed D df (.cmd (CmdExt.cmd (Cmd.assume l e md)) : Statement) =
      Bool.true := by
  simp only [Stmt.defUseWellFormed, HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars,
    HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars, HasVarsImp.definedVars,
    CmdExt.definedVars, Cmd.definedVars, HasOpsImp.getOps, CmdExt.getOps, Cmd.getOps,
    List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨hr, ho⟩, ⟨hr, ho⟩⟩

/-- A check-only assertion (`check`) is def-use well formed when its condition reads only defined
    names and refers to declared operators. -/
theorem Statement.defUseWellFormed_checkOnly {D df : Expression.Ident → Bool}
    {e : Expression.Expr}
    (hr : ∀ x ∈ HasFvars.getFvars (P := Expression) e, D x = Bool.true)
    (ho : ∀ o ∈ HasOps.getOps (P := Expression) e, df o = Bool.true) (l : String)
    (md : Imperative.MetaData Expression) :
    Stmt.defUseWellFormed D df (.cmd (CmdExt.cmd (Cmd.check l e md)) : Statement) =
      Bool.true := by
  simp only [Stmt.defUseWellFormed, HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars,
    HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars, HasVarsImp.definedVars,
    CmdExt.definedVars, Cmd.definedVars, HasOpsImp.getOps, CmdExt.getOps, Cmd.getOps,
    List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true]
  exact ⟨hr, ho⟩

/-- A list of `init`s of distinct names, none defined, each reading defined names and referring
    to declared operators, is def-use well formed. -/
theorem Statements.defUseWellFormed_inits {df : Expression.Ident → Bool} :
    ∀ (inits : List Command) (D : Expression.Ident → Bool),
      (∀ c ∈ inits, ∃ t ty e md, c = .cmd (.init t ty (.det e) md) ∧
        (∀ x ∈ HasFvars.getFvars (P := Expression) e, D x = Bool.true) ∧
        (∀ o ∈ HasOps.getOps (P := Expression) e, df o = Bool.true)) →
      (Block.definedVars (P := Expression) (inits.map .cmd) Bool.false).Nodup →
      (∀ x ∈ Block.definedVars (P := Expression) (inits.map .cmd) Bool.false,
        D x = Bool.false) →
      Block.defUseWellFormed D df (inits.map .cmd) = Bool.true
  | [], _, _, _, _ => rfl
  | c :: cs, D, hI, hnd, hfr => by
    obtain ⟨t, ty, e, md, rfl, hr, ho⟩ := hI c (List.mem_cons_self ..)
    have hdef : Block.definedVars (P := Expression)
        ((CmdExt.cmd (Cmd.init t ty (.det e) md) :: cs).map Stmt.cmd) Bool.false =
        t :: Block.definedVars (P := Expression) (cs.map .cmd) Bool.false := rfl
    rw [hdef, List.nodup_cons] at hnd
    simp only [List.map_cons, Block.defUseWellFormed, Bool.and_eq_true]
    refine ⟨?_, Statements.defUseWellFormed_inits cs _ (fun c hc => ?_) hnd.2 (fun x hx => ?_)⟩
    · have ht := hfr t (by rw [hdef]; exact List.mem_cons_self ..)
      simp only [Stmt.defUseWellFormed, HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars,
        ExprOrNondet.getVars, HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars,
        List.all_nil, Bool.and_true, HasVarsImp.definedVars, CmdExt.definedVars,
        Cmd.definedVars, Bool.not_eq_true, Bool.decide_eq_false, List.all_cons, ht,
        Bool.not_false, Bool.and_self, HasOpsImp.getOps, CmdExt.getOps, Cmd.getOps,
        Bool.and_eq_true, List.all_eq_true]
      exact ⟨fun x hx => hr x hx, fun o hob => ho o hob⟩
    · obtain ⟨t', ty', e', md', rfl, hr', ho'⟩ := hI c (List.mem_cons_of_mem _ hc)
      exact ⟨t', ty', e', md', rfl, fun x hx => by simp [hr' x hx], ho'⟩
    · have hne : x ≠ t := fun h => hnd.1 (h ▸ hx)
      simp [Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars, hne,
        hfr x (by rw [hdef]; exact List.mem_cons_of_mem _ hx)]

/-- A list of commands that define nothing, each def-use well formed, is def-use well
    formed. -/
theorem Statements.defUseWellFormed_noDefs {df : Expression.Ident → Bool}
    {D : Expression.Ident → Bool} :
    ∀ (cs : List Command), (∀ c ∈ cs, CmdExt.definedVars c = [] ∧
      Stmt.defUseWellFormed D df (.cmd c) = Bool.true) →
      Block.defUseWellFormed D df (cs.map .cmd) = Bool.true
  | [], _ => rfl
  | c :: cs, h => by
    obtain ⟨hd, hc⟩ := h c (List.mem_cons_self ..)
    simp only [List.map_cons, Block.defUseWellFormed, Bool.and_eq_true]
    have hD : (fun n => D n || decide (n ∈ Stmt.definedVars (P := Expression)
        (Stmt.cmd c : Statement) Bool.true)) = D := by
      funext n
      simp [Stmt.definedVars, HasVarsImp.definedVars, hd]
    rw [hD]
    exact ⟨hc, Statements.defUseWellFormed_noDefs cs fun c' hc' =>
      h c' (List.mem_cons_of_mem _ hc')⟩

/-- A list of commands that define nothing, each annotated as `Γ` types its names, is
    annotated as `Γ` types them. -/
theorem Statements.fvarTypesWellAnnotated_noDefs {Γ : VarTyping Expression} :
    ∀ (cs : List Command), (∀ c ∈ cs, CmdExt.typedDefinedVars c = [] ∧
      Γ.annotates (HasTypedVarsImp.typedReadVars (P := Expression) c)) →
      Block.fvarTypesWellAnnotated Γ (cs.map .cmd)
  | [], _ => trivial
  | c :: cs, h => by
    obtain ⟨hd, hc⟩ := h c (List.mem_cons_self ..)
    refine ⟨hc, ?_⟩
    have hΓ : Γ.extend (Stmt.typedDefinedVars (P := Expression) (C := Command) (.cmd c)) = Γ := by
      funext y
      simp [Stmt.typedDefinedVars, HasTypedVarsImp.typedDefinedVars, hd, VarTyping.extend]
    rw [hΓ]
    exact Statements.fvarTypesWellAnnotated_noDefs cs fun c' hc' =>
      h c' (List.mem_cons_of_mem _ hc')

/-- After a list of `init`s of distinct names, a name one of them declares has its declared
    type. -/
theorem Statements.extendTyping_inits :
    ∀ (inits : List Command) (Γ : VarTyping Expression),
      (∀ c ∈ inits, ∃ t ty e md, c = .cmd (.init t ty e md)) →
      (Block.definedVars (P := Expression) (inits.map .cmd) Bool.false).Nodup →
      ∀ t ty e md, CmdExt.cmd (Cmd.init t ty e md) ∈ inits →
        Block.extendTyping Γ (inits.map .cmd) t = some ty
  | [], _, _, _, _, _, _, _, h => by simp at h
  | c :: cs, Γ, hI, hnd, t, ty, e, md, hmem => by
    obtain ⟨t0, ty0, e0, md0, rfl⟩ := hI c (List.mem_cons_self ..)
    have hdef : Block.definedVars (P := Expression)
        ((CmdExt.cmd (Cmd.init t0 ty0 e0 md0) :: cs).map Stmt.cmd) Bool.false =
        t0 :: Block.definedVars (P := Expression) (cs.map .cmd) Bool.false := rfl
    rw [hdef, List.nodup_cons] at hnd
    simp only [List.map_cons, Block.extendTyping]
    rcases List.mem_cons.1 hmem with h | h
    · cases h
      rw [extendTyping_of_not_def cs _ (fun c hc => hI c (List.mem_cons_of_mem _ hc)) hnd.1]
      simp [VarTyping.extend, Stmt.typedDefinedVars, HasTypedVarsImp.typedDefinedVars,
        CmdExt.typedDefinedVars, Cmd.typedDefinedVars]
    · exact Statements.extendTyping_inits cs _ (fun c hc => hI c (List.mem_cons_of_mem _ hc)) hnd.2
        t ty e md h

where
  /-- A name no `init` of the list declares keeps its type. -/
  extendTyping_of_not_def : ∀ (cs : List Command) (Γ : VarTyping Expression),
      (∀ c ∈ cs, ∃ t ty e md, c = .cmd (.init t ty e md)) → ∀ {x : Expression.Ident},
      x ∉ Block.definedVars (P := Expression) (cs.map .cmd) Bool.false →
      Block.extendTyping Γ (cs.map .cmd) x = Γ x
    | [], _, _, _, _ => rfl
    | c :: cs, Γ, hI, x, hx => by
      obtain ⟨t0, ty0, e0, md0, rfl⟩ := hI c (List.mem_cons_self ..)
      have hdef : Block.definedVars (P := Expression)
          ((CmdExt.cmd (Cmd.init t0 ty0 e0 md0) :: cs).map Stmt.cmd) Bool.false =
          t0 :: Block.definedVars (P := Expression) (cs.map .cmd) Bool.false := rfl
      rw [hdef, List.mem_cons, not_or] at hx
      simp only [List.map_cons, Block.extendTyping]
      rw [extendTyping_of_not_def cs _ (fun c hc => hI c (List.mem_cons_of_mem _ hc)) hx.2]
      have : t0 ≠ x := fun h => hx.1 h.symm
      simp [VarTyping.extend, Stmt.typedDefinedVars, HasTypedVarsImp.typedDefinedVars,
        CmdExt.typedDefinedVars, Cmd.typedDefinedVars, this]

/-! ## The commands of a statement, at any depth -/

/-- The empty block has no commands. -/
@[simp] theorem stmtsCmds_nil : stmtsCmds [] = [] := rfl

/-- The commands of `s :: ss` are those of `s` followed by those of `ss`. -/
@[simp] theorem stmtsCmds_cons (s : Statement) (ss : Statements) :
    stmtsCmds (s :: ss) = stmtCmds s ++ stmtsCmds ss := rfl

/-- The commands of `a ++ b` are those of `a` followed by those of `b`. -/
@[simp] theorem stmtsCmds_append (a b : Statements) :
    stmtsCmds (a ++ b) = stmtsCmds a ++ stmtsCmds b := by
  induction a with
  | nil => rfl
  | cons s a ih => simp [ih]

/-- The commands of a command statement are that command alone. -/
@[simp] theorem stmtCmds_cmd (c : Command) : stmtCmds (.cmd c) = [c] := rfl

/-- The commands of a block statement are the commands of its body. -/
@[simp] theorem stmtCmds_block {l : String} {b : Statements} {md : MetaData Expression} :
    stmtCmds (.block l b md) = stmtsCmds b := rfl

/-- The commands of a conditional are those of its then-branch followed by those of its
    else-branch. -/
@[simp] theorem stmtCmds_ite {g : ExprOrNondet Expression} {t e : Statements}
    {md : MetaData Expression} : stmtCmds (.ite g t e md) = stmtsCmds t ++ stmtsCmds e := rfl

/-- The commands of a loop are the commands of its body. -/
@[simp] theorem stmtCmds_loop {g : ExprOrNondet Expression} {m : Option Expression.Expr}
    {inv : List (String × Expression.Expr)} {b : Statements} {md : MetaData Expression} :
    stmtCmds (.loop g m inv b md) = stmtsCmds b := rfl

/-- An exit statement has no commands. -/
@[simp] theorem stmtCmds_exit {l : String} {md : MetaData Expression} :
    stmtCmds (.exit l md) = [] := rfl

/-- The commands of a list of command statements are those commands. -/
@[simp] theorem stmtsCmds_map_cmd (cs : List Command) : stmtsCmds (cs.map .cmd) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [ih]

mutual
/-- What a command of a statement reads or writes, the statement reads or writes. -/
private theorem mem_vars_of_mem_stmtCmds : ∀ {s : Statement} {c : Command}, c ∈ stmtCmds s →
    ∀ x ∈ Stmt.modifiedVars (P := Expression) (.cmd c) ++ Stmt.getVars (P := Expression) (.cmd c),
      x ∈ Stmt.modifiedVars s ++ Stmt.getVars s
  | .cmd _, _, hc, x, hx => by
    simp only [stmtCmds_cmd, List.mem_singleton] at hc
    subst hc
    exact hx
  | .block _ b _, _, hc, x, hx => by
    have h := mem_vars_of_mem_stmtsCmds (ss := b) hc x hx
    simpa [Stmt.modifiedVars, Stmt.getVars] using h
  | .ite _ t e _, _, hc, x, hx => by
    simp only [stmtCmds_ite, List.mem_append] at hc
    simp only [Stmt.modifiedVars, Stmt.getVars, List.mem_append]
    rcases hc with hc | hc
    · have h := mem_vars_of_mem_stmtsCmds hc x hx
      simp only [List.mem_append] at h
      grind
    · have h := mem_vars_of_mem_stmtsCmds hc x hx
      simp only [List.mem_append] at h
      grind
  | .loop _ _ _ b _, _, hc, x, hx => by
    have h := mem_vars_of_mem_stmtsCmds (ss := b) hc x hx
    simp only [Stmt.modifiedVars, Stmt.getVars, List.mem_append] at h ⊢
    grind
  | .exit _ _, _, hc, _, _ => by simp at hc

/-- What a command of a list reads or writes, the list reads or writes. -/
theorem mem_vars_of_mem_stmtsCmds : ∀ {ss : Statements} {c : Command}, c ∈ stmtsCmds ss →
    ∀ x ∈ Stmt.modifiedVars (P := Expression) (.cmd c) ++ Stmt.getVars (P := Expression) (.cmd c),
      x ∈ Block.modifiedVars ss ++ Block.getVars ss
  | [], _, hc, _, _ => by simp at hc
  | s :: ss, _, hc, x, hx => by
    simp only [stmtsCmds_cons, List.mem_append] at hc
    simp only [Block.modifiedVars, Block.getVars, List.mem_append]
    rcases hc with hc | hc
    · have h := mem_vars_of_mem_stmtCmds hc x hx
      simp only [List.mem_append] at h
      grind
    · have h := mem_vars_of_mem_stmtsCmds hc x hx
      simp only [List.mem_append] at h
      grind
end

mutual
/-- A command of a statement meets the statement's `AllDeclTys p`. -/
theorem Statement.AllDeclTys.of_mem_stmtCmds {p : LTy → Prop} :
    ∀ {s : Statement} {c : Command}, Statement.AllDeclTys p s → c ∈ stmtCmds s →
      Statement.AllDeclTys p (.cmd c)
  | .cmd _, _, h, hc => by
    simp only [stmtCmds_cmd, List.mem_singleton] at hc
    subst hc
    exact h
  | .block _ b _, _, h, hc => Statements.AllDeclTys.of_mem_stmtsCmds (ss := b) h hc
  | .ite _ t e _, _, h, hc => by
    simp only [stmtCmds_ite, List.mem_append] at hc
    rcases hc with hc | hc
    · exact Statements.AllDeclTys.of_mem_stmtsCmds h.1 hc
    · exact Statements.AllDeclTys.of_mem_stmtsCmds h.2 hc
  | .loop _ _ _ b _, _, h, hc => Statements.AllDeclTys.of_mem_stmtsCmds (ss := b) h hc
  | .exit _ _, _, _, hc => by simp at hc

/-- A command of a list of statements meets the list's `AllDeclTys p`. -/
theorem Statements.AllDeclTys.of_mem_stmtsCmds {p : LTy → Prop} :
    ∀ {ss : Statements} {c : Command}, Statements.AllDeclTys p ss → c ∈ stmtsCmds ss →
      Statement.AllDeclTys p (.cmd c)
  | [], _, _, hc => by simp at hc
  | _ :: _, _, h, hc => by
    simp only [stmtsCmds_cons, List.mem_append] at hc
    rcases hc with hc | hc
    · exact Statement.AllDeclTys.of_mem_stmtCmds h.1 hc
    · exact Statements.AllDeclTys.of_mem_stmtsCmds h.2 hc
end

mutual

/-- The variables a statement defines at any depth are those its commands define. -/
theorem Statement.definedVars_eq_flatMap_stmtCmds : ∀ s : Statement,
    Stmt.definedVars s false = (stmtCmds s).flatMap CmdExt.definedVars
  | .cmd c => by simp [Stmt.definedVars, HasVarsImp.definedVars]
  | .block _ b _ => by simp [Stmt.definedVars, Statements.definedVars_eq_flatMap_stmtsCmds b]
  | .ite _ t e _ => by
    simp [Stmt.definedVars, Statements.definedVars_eq_flatMap_stmtsCmds t,
      Statements.definedVars_eq_flatMap_stmtsCmds e]
  | .loop _ _ _ b _ => by simp [Stmt.definedVars, Statements.definedVars_eq_flatMap_stmtsCmds b]
  | .exit _ _ => by simp [Stmt.definedVars]

/-- The variables a list defines at any depth are those its commands define. -/
theorem Statements.definedVars_eq_flatMap_stmtsCmds : ∀ ss : Statements,
    Block.definedVars ss false = (stmtsCmds ss).flatMap CmdExt.definedVars
  | [] => by simp [Block.definedVars]
  | s :: ss => by
    simp [Block.definedVars, Statement.definedVars_eq_flatMap_stmtCmds s,
      Statements.definedVars_eq_flatMap_stmtsCmds ss]

end

/-- The type arguments of a call of a ground body are determined. -/
theorem Statements.Ground.undetermined {ss : Statements} {n : String}
    {tyArgs : Option (List Expression.Ty)} {args : List (CallArg Expression)}
    {md : Imperative.MetaData Expression} (hg : Statements.Ground ss)
    (hc : CmdExt.call n tyArgs args md ∈ stmtsCmds ss) :
    Lambda.LTys.undetermined (tyArgs.getD []) = Bool.false := by
  have h : ∀ tys, tyArgs = some tys → ∀ ty ∈ tys, Lambda.LTy.GroundMono ty :=
    Statements.AllDeclTys.of_mem_stmtsCmds hg hc
  cases tyArgs with
  | none => rfl
  | some tys =>
    simp only [Lambda.LTys.undetermined, Option.getD_some, List.any_eq_false]
    intro t ht
    obtain ⟨τ, rfl, hτ⟩ := h tys rfl t ht
    simp only [Lambda.LTy.toMonoType?_forAll_nil, hτ.freeVars_eq_nil, List.any_nil,
      Bool.false_eq_true, not_false_eq_true]

/-- A command that declares `x` is an `init` of `x`, so a command list starting with it
    declares `x` there. -/
theorem cmdsInitTy_cons_of_mem {x : Expression.Ident} {c : Command} {cs : List Command}
    (hx : x ∈ Command.definedVars c) : (cmdsInitTy x (c :: cs)).isSome = true := by
  match c with
  | .cmd (.init y ty e md) =>
    simp only [Command.definedVars, CmdExt.definedVars, Cmd.definedVars,
      List.mem_singleton] at hx
    subst hx
    simp [cmdsInitTy]
  | .cmd (.set _ _ _) | .cmd (.assert _ _ _) | .cmd (.check _ _ _) | .cmd (.assume _ _ _)
  | .cmd (.cover _ _ _) =>
    simp [Command.definedVars, CmdExt.definedVars, Cmd.definedVars] at hx
  | .call _ _ _ _ => simp [Command.definedVars, CmdExt.definedVars] at hx

end

public section

/-! ## The expressions of statements

`Statement.collectExprs` and `Statements.collectExprs` push onto an accumulator
(`collectExprsInto`); the equations below give them one clause per statement form. -/

mutual
/-- `collectExprsInto` appends `collectExprs`. -/
private theorem Statement.collectExprsInto_toList (acc : Array Expression.Expr) (s : Statement) :
    (Statement.collectExprsInto acc s).toList = acc.toList ++ Statement.collectExprs s := by
  unfold Statement.collectExprs
  match s with
  | .cmd (.cmd (.assert _ e _)) => simp [Statement.collectExprsInto]
  | .cmd (.cmd (.check _ e _)) => simp [Statement.collectExprsInto]
  | .cmd (.cmd (.assume _ e _)) => simp [Statement.collectExprsInto]
  | .cmd (.cmd (.cover _ e _)) => simp [Statement.collectExprsInto]
  | .cmd (.cmd (.init _ _ e _)) => cases e <;> simp [Statement.collectExprsInto, pushExprOrNondet]
  | .cmd (.cmd (.set _ e _)) => cases e <;> simp [Statement.collectExprsInto, pushExprOrNondet]
  | .cmd (.call _ _ args _) =>
    simp only [Statement.collectExprsInto]
    rw [List.foldl_toList_eq_filterMap (fun | .inArg e => some e | _ => none) ?hg,
      List.foldl_toList_eq_filterMap (fun | .inArg e => some e | _ => none) ?hg]
    · simp
    · intro acc a; cases a <;> simp
  | .block _ ss _ =>
    simp only [Statement.collectExprsInto]
    rw [Statements.collectExprsInto_toList acc ss, Statements.collectExprsInto_toList #[] ss]
    simp
  | .ite c tss ess _ =>
    simp only [Statement.collectExprsInto]
    rw [Statements.collectExprsInto_toList _ ess, Statements.collectExprsInto_toList _ ess,
      Statements.collectExprsInto_toList _ tss, Statements.collectExprsInto_toList _ tss]
    cases c <;> simp [pushExprOrNondet]
  | .loop g m inv body _ =>
    simp only [Statement.collectExprsInto]
    rw [Statements.collectExprsInto_toList _ body, Statements.collectExprsInto_toList _ body,
      List.foldl_push_map, List.foldl_push_map]
    cases g <;> cases m <;> simp [pushExprOrNondet]
  | .exit _ _ => simp [Statement.collectExprsInto]
  termination_by sizeOf s
/-- `collectExprsInto` appends `collectExprs`. -/
private theorem Statements.collectExprsInto_toList (acc : Array Expression.Expr)
    (ss : List Statement) :
    (Statements.collectExprsInto acc ss).toList = acc.toList ++ Statements.collectExprs ss := by
  unfold Statements.collectExprs
  match ss with
  | [] => simp [Statements.collectExprsInto]
  | s :: rest =>
    simp only [Statements.collectExprsInto]
    rw [Statements.collectExprsInto_toList _ rest, Statements.collectExprsInto_toList _ rest,
      Statement.collectExprsInto_toList acc s, Statement.collectExprsInto_toList #[] s]
    simp
  termination_by sizeOf ss
end

/-- The expressions of an `assert` are its condition. -/
@[simp] theorem Statement.collectExprs_assert (l : String) (e : Expression.Expr) (md) :
    Statement.collectExprs (.cmd (.cmd (.assert l e md))) = [e] := by
  simp [Statement.collectExprs, Statement.collectExprsInto]

/-- The expressions of a `check` are its condition. -/
@[simp] theorem Statement.collectExprs_check (l : String) (e : Expression.Expr) (md) :
    Statement.collectExprs (.cmd (.cmd (.check l e md))) = [e] := by
  simp [Statement.collectExprs, Statement.collectExprsInto]

/-- The expressions of an `assume` are its condition. -/
@[simp] theorem Statement.collectExprs_assume (l : String) (e : Expression.Expr) (md) :
    Statement.collectExprs (.cmd (.cmd (.assume l e md))) = [e] := by
  simp [Statement.collectExprs, Statement.collectExprsInto]

/-- The expressions of a `cover` are its condition. -/
@[simp] theorem Statement.collectExprs_cover (l : String) (e : Expression.Expr) (md) :
    Statement.collectExprs (.cmd (.cmd (.cover l e md))) = [e] := by
  simp [Statement.collectExprs, Statement.collectExprsInto]

/-- The expressions of an `init` are its initial value, if it has one. -/
@[simp] theorem Statement.collectExprs_init (x : Expression.Ident) (ty : Expression.Ty)
    (e : ExprOrNondet Expression) (md) :
    Statement.collectExprs (.cmd (.cmd (.init x ty e md))) = ExprOrNondet.toList e := by
  cases e <;> simp [Statement.collectExprs, Statement.collectExprsInto, pushExprOrNondet,
    ExprOrNondet.toList]

/-- The expressions of a `set` are its value, if it is deterministic. -/
@[simp] theorem Statement.collectExprs_set (x : Expression.Ident) (e : ExprOrNondet Expression)
    (md) : Statement.collectExprs (.cmd (.cmd (.set x e md))) = ExprOrNondet.toList e := by
  cases e <;> simp [Statement.collectExprs, Statement.collectExprsInto, pushExprOrNondet,
    ExprOrNondet.toList]

/-- The expressions of a call are its input arguments, in order. -/
@[simp] theorem Statement.collectExprs_call (pn : String) (tys) (args : List (CallArg Expression))
    (md) : Statement.collectExprs (.cmd (.call pn tys args md)) =
      args.filterMap (fun | .inArg e => some e | _ => none) := by
  simp only [Statement.collectExprs, Statement.collectExprsInto]
  rw [List.foldl_toList_eq_filterMap (fun | .inArg e => some e | _ => none) ?hg]
  · simp only [List.nil_append]
    congr 1
  · intro acc a; cases a <;> simp

/-- The expressions of a block are those of its body. -/
@[simp] theorem Statement.collectExprs_block (l : String) (ss : List Statement) (md) :
    Statement.collectExprs (.block l ss md) = Statements.collectExprs ss := by
  simp [Statement.collectExprs, Statement.collectExprsInto, Statements.collectExprs]

/-- The expressions of an `ite` are its guard, if deterministic, then those of its branches. -/
@[simp] theorem Statement.collectExprs_ite (c : ExprOrNondet Expression) (tss ess : List Statement)
    (md) : Statement.collectExprs (.ite c tss ess md) =
      ExprOrNondet.toList c ++ Statements.collectExprs tss ++ Statements.collectExprs ess := by
  have h := Statement.collectExprsInto_toList #[] (.ite c tss ess md)
  simp only [Statement.collectExprsInto, List.nil_append, ] at h
  rw [← h, Statements.collectExprsInto_toList, Statements.collectExprsInto_toList]
  cases c <;> simp [pushExprOrNondet, ExprOrNondet.toList]

/-- The expressions of a loop are its guard, if deterministic, its measure, its invariants,
    then those of its body. -/
@[simp] theorem Statement.collectExprs_loop (g : ExprOrNondet Expression)
    (m : Option Expression.Expr) (inv : List (String × Expression.Expr)) (body : List Statement)
    (md) : Statement.collectExprs (.loop g m inv body md) =
      ExprOrNondet.toList g ++ m.toList ++ inv.map (·.2) ++ Statements.collectExprs body := by
  have h := Statement.collectExprsInto_toList #[] (.loop g m inv body md)
  simp only [Statement.collectExprsInto, List.nil_append, ] at h
  rw [← h, Statements.collectExprsInto_toList, List.foldl_push_map]
  cases g <;> cases m <;> simp [pushExprOrNondet, ExprOrNondet.toList]

/-- An `exit` has no expression. -/
@[simp] theorem Statement.collectExprs_exit (l : String) (md) :
    Statement.collectExprs (.exit l md) = [] := by
  simp [Statement.collectExprs, Statement.collectExprsInto]

/-- The empty list has no expression. -/
@[simp] theorem Statements.collectExprs_nil : Statements.collectExprs [] = [] := by
  simp [Statements.collectExprs, Statements.collectExprsInto]

/-- The expressions of a list are those of its head, then those of its tail. -/
@[simp] theorem Statements.collectExprs_cons (s : Statement) (ss : List Statement) :
    Statements.collectExprs (s :: ss) = Statement.collectExprs s ++ Statements.collectExprs ss := by
  show (Statements.collectExprsInto (Statement.collectExprsInto #[] s) ss).toList = _
  rw [Statements.collectExprsInto_toList]; rfl

/-- The expressions of an appended list are those of each part, in order. -/
@[simp] theorem Statements.collectExprs_append (l₁ l₂ : List Statement) :
    Statements.collectExprs (l₁ ++ l₂) =
      Statements.collectExprs l₁ ++ Statements.collectExprs l₂ := by
  induction l₁ with
  | nil => simp
  | cons s ss ih => simp [ih]

mutual
/-- Mapping a statement's expressions maps its expression list. -/
theorem Statement.collectExprs_mapExpr (f : Expression.Expr → Expression.Expr) (s : Statement) :
    Statement.collectExprs (Stmt.mapExpr f (Command.mapExpr f) s) =
      (Statement.collectExprs s).map f := by
  match s with
  | .cmd (.cmd (.assert _ e _)) => simp [Stmt.mapExpr, Command.mapExpr]
  | .cmd (.cmd (.check _ e _)) => simp [Stmt.mapExpr, Command.mapExpr]
  | .cmd (.cmd (.assume _ e _)) => simp [Stmt.mapExpr, Command.mapExpr]
  | .cmd (.cmd (.cover _ e _)) => simp [Stmt.mapExpr, Command.mapExpr]
  | .cmd (.cmd (.init _ _ e _)) =>
    cases e <;> simp [Stmt.mapExpr, Command.mapExpr, ExprOrNondet.toList]
  | .cmd (.cmd (.set _ e _)) =>
    cases e <;> simp [Stmt.mapExpr, Command.mapExpr, ExprOrNondet.toList]
  | .cmd (.call _ _ args _) =>
    simp only [Stmt.mapExpr, Command.mapExpr, Statement.collectExprs_call]
    induction args with
    | nil => rfl
    | cons a as ih => cases a <;> simp [CallArg.mapInput, ih]
  | .block _ ss _ =>
    simp only [Stmt.mapExpr, Statement.collectExprs_block]
    exact Statements.collectExprs_mapExpr f ss
  | .ite c tss ess _ =>
    have h1 := Statements.collectExprs_mapExpr f tss
    have h2 := Statements.collectExprs_mapExpr f ess
    cases c <;> simp [Stmt.mapExpr, h1, h2, List.map_append, ExprOrNondet.toList]
  | .loop g m inv body _ =>
    have h1 := Statements.collectExprs_mapExpr f body
    cases g <;> cases m <;>
      simp [Stmt.mapExpr, h1, List.map_append, ExprOrNondet.toList]
  | .exit _ _ => simp [Stmt.mapExpr]
  termination_by sizeOf s
/-- Mapping a block's expressions maps its expression list. -/
theorem Statements.collectExprs_mapExpr (f : Expression.Expr → Expression.Expr)
    (ss : List Statement) :
    Statements.collectExprs (Block.mapExpr f (Command.mapExpr f) ss) =
      (Statements.collectExprs ss).map f := by
  match ss with
  | [] => simp [Block.mapExpr]
  | s :: rest =>
    simp only [Block.mapExpr, Statements.collectExprs_cons, List.map_append]
    rw [Statement.collectExprs_mapExpr, Statements.collectExprs_mapExpr]
  termination_by sizeOf ss
end

/-- `Statements.mapExprs` is `Block.mapExpr`. -/
theorem Statements.mapExprs_eq_block (f : Expression.Expr → Expression.Expr) (ss : Statements) :
    Statements.mapExprs f ss = Block.mapExpr f (Command.mapExpr f) ss := by
  induction ss with
  | nil => simp [Statements.mapExprs, Block.mapExpr]
  | cons s ss ih =>
    simp only [Statements.mapExprs, List.map_cons, Block.mapExpr] at ih ⊢
    rw [← ih]; rfl

/-- `Command.mapExpr fe` is `mapCmdWith fe` with the identity on types. -/
theorem Command.mapExpr_eq_mapCmdWith (fe : Expression.Expr → Expression.Expr) (c : Command) :
    Command.mapExpr fe c = mapCmdWith fe id c := by
  cases c with
  | cmd cc =>
    cases cc with
    | init x ty e md =>
      cases ty
      cases e <;> simp [Command.mapExpr, mapCmdWith, mapLTyTys, ExprOrNondet.map]
    | set x e md => cases e <;> simp [Command.mapExpr, mapCmdWith, ExprOrNondet.map]
    | _ => simp [Command.mapExpr, mapCmdWith]
  | call pname tyArgs args md =>
    simp only [Command.mapExpr, mapCmdWith]
    congr 1
    cases tyArgs with
    | none => rfl
    | some tys =>
      simp only [Option.map_some, Option.some.injEq]
      exact (List.map_id'' (fun t => by cases t; simp [mapLTyTys]) tys).symm

section CollectMapExprs

variable {β : Type} {fe : Expression.Expr → List β} {ft : LMonoTy → List β}
  {E : Expression.Expr → Expression.Expr}

/-- Mapping the expressions of a command by `E` keeps what `cmdCollect` lists, when `fe` collects
    the same from `E e` as from `e`. -/
theorem cmdCollect_mapExpr (hE : ∀ e, fe (E e) = fe e) (c : Command) :
    cmdCollect fe ft (Command.mapExpr E c) = cmdCollect fe ft c := by
  cases c with
  | cmd cc =>
    cases cc with
    | init _ ty e _ =>
      cases e <;> simp [Command.mapExpr, cmdCollect, CmdExt.initTypes, Cmd.initTypes,
        Statement.cmdTyArgs, Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList, hE]
    | set _ e _ =>
      cases e <;> simp [Command.mapExpr, cmdCollect, CmdExt.initTypes, Cmd.initTypes,
        Statement.cmdTyArgs, Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList, hE]
    | _ =>
      simp [Command.mapExpr, cmdCollect, CmdExt.initTypes, Cmd.initTypes, Statement.cmdTyArgs,
        Statement.cmdExprs, Cmd.readExprs, hE]
  | call _ tyArgs args _ =>
    have hargs : (CallArg.getInputExprs (args.map (CallArg.mapInput E))).flatMap fe =
        (CallArg.getInputExprs args).flatMap fe := by
      induction args with
      | nil => rfl
      | cons a rest ih =>
        cases a with
        | inArg e =>
          simp only [List.map_cons, CallArg.mapInput, CallArg.getInputExprs_cons_inArg,
            List.flatMap_cons, hE, ih]
        | inoutArg id =>
          simp only [List.map_cons, CallArg.mapInput, CallArg.getInputExprs_cons_inoutArg,
            List.flatMap_cons, ih]
        | outArg id =>
          simp only [List.map_cons, CallArg.mapInput, CallArg.getInputExprs_cons_outArg, ih]
    simp only [Command.mapExpr, cmdCollect, CmdExt.initTypes, Statement.cmdTyArgs,
      Statement.cmdExprs, hargs]

/-- Mapping the expressions of a statement list by `E` keeps what `stmtsCollect` lists, when `fe`
    collects the same from `E e` as from `e`. -/
theorem stmtsCollect_mapExprs (hE : ∀ e, fe (E e) = fe e) (ss : List Statement) :
    stmtsCollect fe ft (Statements.mapExprs E ss) = stmtsCollect fe ft ss := by
  rw [Statements.mapExprs_eq_block]
  induction ss using Block.mapExpr.induct
    (motive1 := fun s => stmtCollect fe ft (Stmt.mapExpr E (Command.mapExpr E) s) =
      stmtCollect fe ft s) <;>
    simp_all [Stmt.mapExpr, Block.mapExpr, stmtCollect, stmtsCollect,
      stmtOwnCollect, ExprOrNondet.toList, Statement.loopExprs, cmdCollect_mapExpr hE,
      List.flatMap_map, Option.toList_map]

end CollectMapExprs

section MapExprsMRun

variable {σ : Type} {h : Expression.Expr → StateM σ Expression.Expr}
  {k : Expression.Expr → Expression.Expr}

/-- A command whose expressions `h` maps to `k` of them, whatever the state, is mapped by
    `Command.mapExprM h` to `Command.mapExpr k`. -/
theorem Command.mapExprM_run (hk : ∀ e s, ∃ s', (h e).run s = (k e, s')) (c : Command)
    (s : σ) : ∃ s', (Command.mapExprM h c).run s = (Command.mapExpr k c, s') := by
  cases c with
  | cmd c =>
    cases c with
    | init n ty e md =>
      cases e with
      | det e =>
        obtain ⟨s1, h1⟩ := hk e s
        simp only [StateT.run] at h1
        exact ⟨s1, by simp only [Command.mapExprM, Command.mapExpr, StateT.run, bind, StateT.bind,
          h1, pure, StateT.pure]⟩
      | nondet => exact ⟨s, rfl⟩
    | set n e md =>
      cases e with
      | det e =>
        obtain ⟨s1, h1⟩ := hk e s
        simp only [StateT.run] at h1
        exact ⟨s1, by simp only [Command.mapExprM, Command.mapExpr, StateT.run, bind, StateT.bind,
          h1, pure, StateT.pure]⟩
      | nondet => exact ⟨s, rfl⟩
    | assert l e md | check l e md | assume l e md | cover l e md =>
      obtain ⟨s1, h1⟩ := hk e s
      simp only [StateT.run] at h1
      exact ⟨s1, by simp only [Command.mapExprM, Command.mapExpr, StateT.run, bind, StateT.bind,
        h1, pure, StateT.pure]⟩
  | call pn tys args md =>
    obtain ⟨s', hs'⟩ := mapM_run_fst (fun (a : CallArg Expression) => match a with
        | .inArg e => do return CallArg.inArg (← h e)
        | a => pure a) (CallArg.mapInput k) args (fun a _ s => by
          cases a with
          | inArg e =>
            obtain ⟨s1, h1⟩ := hk e s
            simp only [StateT.run] at h1
            exact ⟨s1, by simp only [StateT.run, bind, StateT.bind, h1, pure, StateT.pure,
              CallArg.mapInput]⟩
          | inoutArg x => exact ⟨s, rfl⟩
          | outArg x => exact ⟨s, rfl⟩) s
    simp only [StateT.run, bind, pure] at hs'
    refine ⟨s', ?_⟩
    simp only [Command.mapExprM, Command.mapExpr, StateT.run, bind, StateT.bind, pure,
      StateT.pure]
    erw [hs']

mutual
/-- A statement whose expressions `h` maps to `k` of them, whatever the state, is mapped by
    `Stmt.mapExprM` to `Stmt.mapExpr`. -/
theorem Statement.mapExprM_run (hk : ∀ e s, ∃ s', (h e).run s = (k e, s')) (st : Statement)
    (s : σ) : ∃ s', (Stmt.mapExprM h (Command.mapExprM h) st).run s =
      (Stmt.mapExpr k (Command.mapExpr k) st, s') := by
  have hm : ∀ (m : Option Expression.Expr) s, ∃ s', (m.mapM h).run s = (m.map k, s') :=
    fun m s => optionMapM_run_fst h k m (fun e _ s => hk e s) s
  have hi : ∀ (inv : List (String × Expression.Expr)) s, ∃ s',
      (inv.mapM (fun (p : String × Expression.Expr) => match p with
        | (l, e) => do return (l, ← h e))).run s = (inv.map fun (l, e) => (l, k e), s') :=
    fun inv s => mapM_run_fst _ (fun (p : String × Expression.Expr) => match p with
      | (l, e) => (l, k e)) inv (fun ⟨l, e⟩ _ s => by
        obtain ⟨s1, h1⟩ := hk e s
        simp only [StateT.run] at h1
        exact ⟨s1, by simp only [StateT.run, bind, StateT.bind, h1, pure, StateT.pure]⟩) s
  match st with
  | .cmd c =>
    obtain ⟨s', hs'⟩ := Command.mapExprM_run hk c s
    simp only [StateT.run] at hs'
    exact ⟨s', by simp only [Stmt.mapExprM, Stmt.mapExpr, StateT.run, bind, StateT.bind, hs',
      pure, StateT.pure]⟩
  | .block l ss md =>
    obtain ⟨s', hs'⟩ := Block.mapExprM_run hk ss s
    simp only [StateT.run] at hs'
    exact ⟨s', by simp only [Stmt.mapExprM, Stmt.mapExpr, StateT.run, bind, StateT.bind, hs',
      pure, StateT.pure]⟩
  | .ite (.det c) tss ess md =>
    obtain ⟨s0, h0⟩ := hk c s
    obtain ⟨s1, h1⟩ := Block.mapExprM_run hk tss s0
    obtain ⟨s2, h2⟩ := Block.mapExprM_run hk ess s1
    simp only [StateT.run] at h0 h1 h2
    exact ⟨s2, by simp only [Stmt.mapExprM, Stmt.mapExpr, StateT.run, bind, StateT.bind, h0,
      h1, h2, pure, StateT.pure]⟩
  | .ite .nondet tss ess md =>
    obtain ⟨s1, h1⟩ := Block.mapExprM_run hk tss s
    obtain ⟨s2, h2⟩ := Block.mapExprM_run hk ess s1
    simp only [StateT.run] at h1 h2
    exact ⟨s2, by simp only [Stmt.mapExprM, Stmt.mapExpr, StateT.run, bind, StateT.bind, h1, h2,
      pure, StateT.pure]⟩
  | .loop (.det gd) m inv body md =>
    obtain ⟨s0, h0⟩ := hk gd s
    obtain ⟨s1, h1⟩ := hm m s0
    obtain ⟨s2, h2⟩ := hi inv s1
    obtain ⟨s3, h3⟩ := Block.mapExprM_run hk body s2
    simp only [StateT.run, bind, pure] at h0 h1 h2 h3
    exact ⟨s3, by simp only [Stmt.mapExprM, Stmt.mapExpr, StateT.run, bind, StateT.bind, h0,
      h1, h2, h3, pure, StateT.pure]⟩
  | .loop .nondet m inv body md =>
    obtain ⟨s1, h1⟩ := hm m s
    obtain ⟨s2, h2⟩ := hi inv s1
    obtain ⟨s3, h3⟩ := Block.mapExprM_run hk body s2
    simp only [StateT.run, bind, pure] at h1 h2 h3
    exact ⟨s3, by simp only [Stmt.mapExprM, Stmt.mapExpr, StateT.run, bind, StateT.bind, h1, h2,
      h3, pure, StateT.pure]⟩
  | .exit l md => exact ⟨s, by simp [Stmt.mapExprM, Stmt.mapExpr, StateT.run, pure, StateT.pure]⟩
  termination_by sizeOf st

/-- A statement list whose expressions `h` maps to `k` of them, whatever the state, is mapped
    by `Block.mapExprM` to `Block.mapExpr`. -/
theorem Block.mapExprM_run (hk : ∀ e s, ∃ s', (h e).run s = (k e, s'))
    (ss : List Statement) (s : σ) : ∃ s', (Block.mapExprM h (Command.mapExprM h) ss).run s =
      (Block.mapExpr k (Command.mapExpr k) ss, s') := by
  match ss with
  | [] => exact ⟨s, by simp [Block.mapExprM, Block.mapExpr, StateT.run, pure, StateT.pure]⟩
  | st :: rest =>
    obtain ⟨s1, h1⟩ := Statement.mapExprM_run hk st s
    obtain ⟨s2, h2⟩ := Block.mapExprM_run hk rest s1
    simp only [StateT.run] at h1 h2
    exact ⟨s2, by simp only [Block.mapExprM, Block.mapExpr, StateT.run, bind, StateT.bind, h1,
      h2, pure, StateT.pure]⟩
  termination_by sizeOf ss
end

/-- A statement list whose expressions `h` maps to `k` of them, whatever the state, is mapped
    by `Statements.mapExprsM h` to `Statements.mapExprs k`. -/
theorem Statements.mapExprsM_run (hk : ∀ e s, ∃ s', (h e).run s = (k e, s'))
    (ss : Statements) (s : σ) :
    ∃ s', (Statements.mapExprsM h ss).run s = (Statements.mapExprs k ss, s') :=
  mapM_run_fst _ _ ss (fun st _ s => Statement.mapExprM_run hk st s) s

end MapExprsMRun

section CollectOfExprs

variable {β : Type} (fe : Expression.Expr → List β) (ft : LMonoTy → List β)

mutual
/-- **What a collector collects from an expression of a statement without calls, it collects from
    the statement.** -/
theorem stmtCollect_of_mem_collectExprs (s : Statement) (hnc : Statement.noCalls s = true)
    {e : Expression.Expr} (he : e ∈ Statement.collectExprs s) :
    ∀ b ∈ fe e, b ∈ stmtCollect fe ft s := by
  intro b hb
  match s, hnc, he with
  | .cmd c, hnc, he =>
    obtain ⟨c', rfl⟩ := exists_baseCmd_of_noCalls hnc
    rw [stmtCollect_cmd]
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, ?_, hb⟩)
    cases c' with
    | init x ty e' md =>
      simp only [Statement.collectExprs_init] at he
      simpa [Statement.cmdExprs, Cmd.readExprs] using he
    | set x e' md =>
      simp only [Statement.collectExprs_set] at he
      simpa [Statement.cmdExprs, Cmd.readExprs] using he
    | assert l e' md =>
      simp only [Statement.collectExprs_assert, List.mem_singleton] at he
      simp [Statement.cmdExprs, Cmd.readExprs, he]
    | check l e' md =>
      simp only [Statement.collectExprs_check, List.mem_singleton] at he
      simp [Statement.cmdExprs, Cmd.readExprs, he]
    | assume l e' md =>
      simp only [Statement.collectExprs_assume, List.mem_singleton] at he
      simp [Statement.cmdExprs, Cmd.readExprs, he]
    | cover l e' md =>
      simp only [Statement.collectExprs_cover, List.mem_singleton] at he
      simp [Statement.cmdExprs, Cmd.readExprs, he]
  | .block l bss md, hnc, he =>
    rw [stmtCollect_block]
    rw [Statement.collectExprs_block] at he
    exact stmtsCollect_of_mem_collectExprs bss (noCalls_block hnc) he b hb
  | .ite c tss ess md, hnc, he =>
    rw [stmtCollect_ite]
    rw [Statement.collectExprs_ite] at he
    obtain ⟨hnt, hne⟩ := noCalls_ite hnc
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, he, hb⟩)
      · exact List.mem_append_right _ (List.mem_append_left _
          (stmtsCollect_of_mem_collectExprs tss hnt he b hb))
    · exact List.mem_append_right _ (List.mem_append_right _
        (stmtsCollect_of_mem_collectExprs ess hne he b hb))
  | .loop g m i body md, hnc, he =>
    rw [stmtCollect_loop]
    rw [Statement.collectExprs_loop] at he
    rcases List.mem_append.mp he with he | he
    · refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, ?_, hb⟩)
      simpa [Statement.loopExprs, List.append_assoc] using he
    · exact List.mem_append_right _
        (stmtsCollect_of_mem_collectExprs body (noCalls_loop hnc) he b hb)
  | .exit l md, _, he => simp at he
  termination_by sizeOf s

/-- **What a collector collects from an expression of a statement list without calls, it collects
    from the list.** -/
theorem stmtsCollect_of_mem_collectExprs (ss : List Statement)
    (hnc : Statements.noCalls ss = true) {e : Expression.Expr}
    (he : e ∈ Statements.collectExprs ss) : ∀ b ∈ fe e, b ∈ stmtsCollect fe ft ss := by
  intro b hb
  match ss, hnc, he with
  | [], _, he => simp at he
  | s :: rest, hnc, he =>
    obtain ⟨h1, h2⟩ := noCalls_cons hnc
    rw [stmtsCollect_cons]
    rw [Statements.collectExprs_cons] at he
    rcases List.mem_append.mp he with he | he
    · exact List.mem_append_left _ (stmtCollect_of_mem_collectExprs s h1 he b hb)
    · exact List.mem_append_right _ (stmtsCollect_of_mem_collectExprs rest h2 he b hb)
  termination_by sizeOf ss
end

end CollectOfExprs

/-! ## Mapping the expressions of statements -/

section MapExprs

variable {r : Expression.Expr → Expression.Expr}

/-- Mapping the expressions of a command statement maps those of the command. -/
theorem Statement.mapExprs_cmd (c : Command) :
    Statement.mapExprs r (.cmd c) = .cmd (Command.mapExpr r c) := by
  simp [Statement.mapExprs, Stmt.mapExpr]

/-- Mapping the expressions of a block maps those of its statements. -/
theorem Statement.mapExprs_block (l : String) (ss : List Statement) (md : MetaData Expression) :
    Statement.mapExprs r (.block l ss md) = .block l (Statements.mapExprs r ss) md := by
  simp [Statement.mapExprs, Stmt.mapExpr, Statements.mapExprs_eq_block]

/-- Mapping the expressions of a conditional maps its guard and those of its branches. -/
theorem Statement.mapExprs_ite (c : ExprOrNondet Expression) (tss ess : List Statement)
    (md : MetaData Expression) :
    Statement.mapExprs r (.ite c tss ess md) =
      .ite (c.map r) (Statements.mapExprs r tss) (Statements.mapExprs r ess) md := by
  cases c <;> simp [Statement.mapExprs, Stmt.mapExpr, Statements.mapExprs_eq_block,
    ExprOrNondet.map]

/-- Mapping the expressions of a loop maps its guard, measure and invariants and those of
    its body. -/
theorem Statement.mapExprs_loop (g : ExprOrNondet Expression) (m : Option Expression.Expr)
    (inv : List (String × Expression.Expr)) (body : List Statement) (md : MetaData Expression) :
    Statement.mapExprs r (.loop g m inv body md) =
      .loop (g.map r) (m.map r) (inv.map fun (l, e) => (l, r e)) (Statements.mapExprs r body)
        md := by
  cases g <;> simp [Statement.mapExprs, Stmt.mapExpr, Statements.mapExprs_eq_block,
    ExprOrNondet.map]

/-- Mapping the expressions of an exit leaves it unchanged. -/
theorem Statement.mapExprs_exit (l : String) (md : MetaData Expression) :
    Statement.mapExprs r (.exit l md) = .exit l md := by
  simp [Statement.mapExprs, Stmt.mapExpr]

end MapExprs

end -- public section

end Core
