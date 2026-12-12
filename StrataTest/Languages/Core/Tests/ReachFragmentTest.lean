/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Languages.Core.InterpreterReachCheck
import Strata.Languages.Core.FactoryInterp
import Strata.Languages.Core.ProcedureProps
import Strata.Languages.Core.InterpreterReplay
import Strata.DL.Imperative.InterpreterConfig
import Strata.DL.Imperative.InterpreterCFGProps
import Strata.DL.Imperative.StmtCFGCallSemantics
import Strata.DL.Imperative.StmtSemantics
import Strata.DL.Imperative.CmdSemantics
import Strata.Util.ListMap
import Strata.DL.Imperative.Stmt

/-! # The static criterion of computable evaluation on examples

* The fragment check (`Core.inFragment`) over `Core.Factory` accepts integer arithmetic and
  comparisons on variables, conditionals, equalities and the Boolean connectives, and rejects a
  division (its concrete evaluator is undefined on a zero divisor), a quantifier, a map read and
  an operator annotated with a type that is not an instance of its signature.
* `wGenuine_of_fragment`: the program `call w()`, whose callee body is `assert fail : false`,
  passes the static criterion (`Core.programInFragment`), so the replay completeness corollary for
  deterministic programs of the fragment
  (`Core.core_replayComplete_of_deterministic_programInFragment`) gives `genuine` from a bare
  reference run, every hypothesis beyond the criterion being discharged.
* `wcGenuine_of_fragment`: the same for the program `call wc()`, whose callee `wcProc` has a CFG
  body: one block `assert fail : false` followed by `finish`.
* The procedure check (`Core.procInFragment`) accepts a CFG body whose block guard is in the
  fragment (`cProcIn`) and rejects one whose guard is a division (`cProcOut`). -/

namespace ReachFragmentTest

open Core Imperative Lambda

/-- The integer type. -/
private def intTy : LMonoTy := .int
/-- The Boolean type. -/
private def boolTy : LMonoTy := .bool

/-- The variable `x : int`. -/
private def xE : Expression.Expr := .fvar default ⟨"x", ()⟩ (some intTy)
/-- The variable `y : int`. -/
private def yE : Expression.Expr := .fvar default ⟨"y", ()⟩ (some intTy)
/-- An integer literal. -/
private def lit (i : Int) : Expression.Expr := .intConst default i

/-- A binary operator applied to two arguments, annotated with the type `a → a → b`. -/
private def bin (name : String) (a b : LMonoTy) (x y : Expression.Expr) : Expression.Expr :=
  .app default (.app default (.op default ⟨name, ()⟩ (some (.arrow a (.arrow a b)))) x) y

/-- `x + 1 < y`. -/
private def e1 : Expression.Expr :=
  bin "Int.Lt" intTy boolTy (bin "Int.Add" intTy intTy xE (lit 1)) yE

/-- `if x < y then x - y else y * 2`. -/
private def e2 : Expression.Expr :=
  .ite default (bin "Int.Lt" intTy boolTy xE yE) (bin "Int.Sub" intTy intTy xE yE)
    (bin "Int.Mul" intTy intTy yE (lit 2))

/-- `(x == y) && (x <= y)`. -/
private def e3 : Expression.Expr :=
  bin "Bool.And" boolTy boolTy (.eq default xE yE) (bin "Int.Le" intTy boolTy xE yE)

/-- `x div 0`. -/
private def e4 : Expression.Expr := bin "Int.Div" intTy intTy xE (lit 0)

/-- `∀ z : int. z == z`. -/
private def e5 : Expression.Expr :=
  .quant default .all "z" (some intTy) (.bvar default 0) (.eq default (.bvar default 0) (.bvar default 0))

/-- `x + 1` with the operator annotated `bool → bool → bool`, not an instance of `Int.Add`'s
    signature. -/
private def e6 : Expression.Expr := bin "Int.Add" boolTy boolTy xE (lit 1)

#guard inFragment Core.Factory e1
#guard inFragment Core.Factory e2
#guard inFragment Core.Factory e3
#guard !inFragment Core.Factory e4
#guard !inFragment Core.Factory e5
#guard !inFragment Core.Factory e6

/-! Real values stay out of the fragment. The semantics of `real` is `Strata.Util.Real`, so
`havoc x` at a variable holding a real can pick an irrational value, which no literal denotes
and so the engine cannot replay. No literal or annotation of result type `real` is in the
fragment, and no variable is declared at a type that is not a literal type, real-reaching sorts
included. -/

/-- The real type. -/
private def realTy : LMonoTy := .tcons "real" []
/-- A real literal. -/
private def rlit : Expression.Expr := .const Core.valueLoc (.rationalConst (3 / 2))

/-- `if x < y then 1.5 else 1.5`: a conditional on real literals. -/
private def e7 : Expression.Expr := .ite Core.coreLoc (bin "Int.Lt" intTy boolTy xE yE) rlit rlit

/-- `select(m, x)` with `m : Map int real`: the polymorphic map read instantiated at `real`. -/
private def e8 : Expression.Expr :=
  .app Core.coreLoc (.app Core.coreLoc (.op Core.coreLoc ⟨"select", ()⟩
    (some (.arrow (.tcons "Map" [intTy, realTy]) (.arrow intTy realTy))))
    (.fvar Core.coreLoc ⟨"m", ()⟩ (some (.tcons "Map" [intTy, realTy])))) xE

/-- `x + 1` with the operator unannotated. -/
private def e9 : Expression.Expr :=
  .app Core.coreLoc (.app Core.coreLoc (.op Core.coreLoc ⟨"Int.Add", ()⟩ none) xE) (lit 1)

#guard !inFragment Core.Factory e7
#guard !inFragment Core.Factory e8
#guard !inFragment Core.Factory e9
#guard !inFragment Core.Factory rlit
#guard !isLitTy (.forAll [] realTy)
#guard !isLitTy (.forAll [] (.tcons "Map" [intTy, realTy]))
-- A datatype, whatever its fields: here one with a real field.
#guard !isLitTy (.forAll [] (.tcons "RealBox" []))
#guard isLitTy (.forAll [] intTy)

/-- Core's factory, modeled by its interpretation `Core.factoryInterp`. -/
private noncomputable def M0 : Expression.Factory :=
  ⟨Core.Factory, Core.factoryInterp, fun _ => .bool⟩

/-- Empty metadata. -/
private def md : MetaData Expression := #[]
/-- The literal `false`. -/
private def ffE : Expression.Expr := .boolConst default false

/-- The callee: no formals, no spec clauses, body `assert fail : false`. -/
def wProc : Procedure :=
  { header := { name := ⟨"w", ()⟩, typeArgs := [], inputs := [], outputs := [] },
    spec := { preconditions := [], postconditions := [] },
    body := .structured [.cmd (.cmd (.assert "fail" ffE md))] false }

/-- The procedure table: `"w"` resolves to `wProc`. -/
def wPi : String → Option Procedure := fun n => if n = "w" then some wProc else none

/-- The caller environment: the empty store over Core's factory. -/
def wEnv : Imperative.IEnv Expression := .ofStore (fun _ => none) Core.Factory

/-- The counterexample: the call, with an empty oracle. -/
def wCex : CexA Expression Command :=
  { cfg := .stmts [.cmd (.call "w" none [] md)] wEnv, oracle := [] }

/-- The target: the callee's assert. -/
def wTarget : AssertId Expression := { label := "fail", md := md }

/-- A bare reference run of `wCex.cfg`, stopped right after the call, emits the callee's failing
    assertion. -/
private theorem wRefRun :
    ∃ evs final, CoreStepStarE wPi (wCex.cfg.abs M0) evs final ∧
      ∃ ev ∈ evs, RefFailure wTarget ev :=
  ⟨_, _, .step _ _ _ _ _ .step_stmts_cons
    (.step _ _ _ _ _ (.step_seq_inner (.step_cmd (.call_sem (n := "w") (tyArgs := none) (p := wProc)
      (σAO := Calls.withOldSnapshots (Calls.inoutParams wProc.header) emptyStore) rfl rfl
      ⟨[], [], .eval_none, .read_none, ⟨_, _, .init_none, .init_none, rfl⟩⟩
      (.structured (.step _ _ _ _ _ .step_block
        (.step _ _ _ _ _ (.step_block_body .step_stmts_cons)
        (.step _ _ _ _ _ (.step_block_body (.step_seq_inner (.step_cmd (.cmd_sem .eval_assert))))
        (.step _ _ _ _ _ (.step_block_body .step_seq_done)
        (.step _ _ _ _ _ (.step_block_body .step_stmts_nil)
        (.step _ _ _ _ _ .step_block_done (.refl _))))))))
      ⟨List.nodup_nil, [], .read_none, .update_none, .nil⟩)))
    (.refl _)),
    .assert ⟨M0, Calls.withOldSnapshots (Calls.inoutParams wProc.header) emptyStore, "fail", ffE,
      md⟩, by simp [wProc, IEnv.abs],
    rfl, rfl, LExpr.denoteEval_boolConst⟩

/-- **Replay completeness for `wCex` from the static criterion**: replaying `wCex` with its own
    (empty) oracle reaches the callee's failing assert at every sufficiently large fuel and
    call-depth limit; the criterion is checked by `decide`. -/
theorem wGenuine_of_fragment :
    ∃ f0, ∀ fuel d, f0 ≤ fuel → f0 ≤ d → genuine wPi wTarget fuel wCex d := by
  obtain ⟨_, _, hrun, hfail⟩ := wRefRun
  refine core_replayComplete_of_deterministic_programInFragment wPi [wProc]
    (fun n p h => ?_) (fragmentFactoryWF_coreFactory M0 rfl) wTarget wCex
    (show IConfig.Denoting M0 (.stmts _ wEnv) from ⟨by simp [wEnv, IEnv.ofStore,
      RStore.Denoting, IStore.get, IStore.ofStore, InterpLang.writesFind?_empty], rfl⟩)
    trivial ((programInFragment_iff _ _ _).2 ⟨?_, ?_⟩) ⟨rfl, fun x v h => ?_⟩ ?_ hrun hfail
  · unfold wPi at h
    split at h <;> simp_all
  · simp [wCex, IConfig.abs, ConfigInFragment, BlockInFragment, StmtInFragment, CmdInFragment,
      Calls.getInputExprs]
  · simp only [List.mem_singleton, forall_eq]
    refine ⟨rfl, .inl ⟨_, _, rfl, ?_⟩, by simp [wProc, ListMap.toList],
      by simp [wProc, ListMap.toList]⟩
    exact ⟨⟨.const default _ rfl, rfl⟩, trivial⟩
  · simp [wEnv, IEnv.abs, InterpLang.absStore, IEnv.ofStore, IStore.get,
      IStore.ofStore, InterpLang.writesFind?_empty] at h
  · refine ⟨?_, fun n _ p ss _ hp hss => ?_, fun n _ p g _ hp hg => ?_, fun n _ p hp hb => ?_⟩
    · refine ⟨?_, ?_⟩ <;> simp only [wCex, IConfig.abs, Config.noNondetGuards, Config.allCmds]
      · unfold Block.noNondetGuards Stmt.noNondetGuards Block.noNondetGuards
        rfl
      · unfold Block.allCmds Stmt.allCmds Block.allCmds
        rfl
    · obtain ⟨p₀, hp₀, hinst⟩ := Option.bind_eq_some_iff.1 hp
      unfold wPi at hp₀
      split at hp₀
      · cases hp₀
        obtain ⟨-, rfl⟩ := (Procedure.instantiateTypes_of_typeArgs_nil rfl).1 hinst
        cases hss
        refine ⟨?_, ?_⟩
        · unfold Block.noNondetGuards Stmt.noNondetGuards Block.noNondetGuards
          rfl
        · unfold Block.allCmds Stmt.allCmds Block.allCmds
          rfl
      · cases hp₀
    · obtain ⟨p₀, hp₀, hinst⟩ := Option.bind_eq_some_iff.1 hp
      unfold wPi at hp₀
      split at hp₀
      · cases hp₀
        obtain ⟨-, rfl⟩ := (Procedure.instantiateTypes_of_typeArgs_nil rfl).1 hinst
        cases hg
      · cases hp₀
    · obtain ⟨p₀, hp₀, hinst⟩ := Option.bind_eq_some_iff.1 hp
      unfold wPi at hp₀
      split at hp₀
      · cases hp₀
        obtain ⟨-, rfl⟩ := (Procedure.instantiateTypes_of_typeArgs_nil rfl).1 hinst
        cases hb
      · cases hp₀

/-- The callee with a CFG body: no formals, no spec clauses, one block `b` running
    `assert fail : false` and then `finish`. -/
def wcProc : Procedure :=
  { header := { name := ⟨"wc", ()⟩, typeArgs := [], inputs := [], outputs := [] },
    spec := { preconditions := [], postconditions := [] },
    body := .cfg (CFG.mk "b"
      [("b", BasicBlock.mk [.cmd (.assert "fail" ffE md)] (.finish md) .empty)]) false }

/-- The procedure table: `"wc"` resolves to `wcProc`. -/
def wcPi : String → Option Procedure := fun n => if n = "wc" then some wcProc else none

/-- The counterexample: the call of `wc`, with an empty oracle. -/
def wcCex : CexA Expression Command :=
  { cfg := .stmts [.cmd (.call "wc" none [] md)] wEnv, oracle := [] }

/-- A bare reference run of `wcCex.cfg`, stopped right after the call, emits the callee's failing
    assertion. -/
private theorem wcRefRun :
    ∃ evs final, CoreStepStarE wcPi (wcCex.cfg.abs M0) evs final ∧
      ∃ ev ∈ evs, RefFailure wTarget ev :=
  ⟨_, _, .step _ _ _ _ _ .step_stmts_cons
    (.step _ _ _ _ _ (.step_seq_inner (.step_cmd (.call_sem (n := "wc") (tyArgs := none)
      (p := wcProc)
      (σAO := Calls.withOldSnapshots (Calls.inoutParams wcProc.header) emptyStore) rfl rfl
      ⟨[], [], .eval_none, .read_none, ⟨_, _, .init_none, .init_none, rfl⟩⟩
      (.cfg (.step _ _ _ _ _ (.fetch rfl)
        (.step _ _ _ _ _ (.step_cmd (EvalCmdExtE.cmd_sem .eval_assert))
        (.step _ _ _ _ _ .finish (.refl _)))))
      ⟨List.nodup_nil, [], .read_none, .update_none, .nil⟩)))
    (.refl _)),
    .assert ⟨M0, Calls.withOldSnapshots (Calls.inoutParams wcProc.header) emptyStore, "fail", ffE,
      md⟩, by simp [wcProc, IEnv.abs],
    rfl, rfl, LExpr.denoteEval_boolConst⟩

/-- **Replay completeness for `wcCex` from the static criterion**: replaying `wcCex` with its own
    (empty) oracle reaches the failing assert of the CFG callee at every sufficiently large fuel
    and call-depth limit. -/
theorem wcGenuine_of_fragment :
    ∃ f0, ∀ fuel d, f0 ≤ fuel → f0 ≤ d → genuine wcPi wTarget fuel wcCex d := by
  obtain ⟨_, _, hrun, hfail⟩ := wcRefRun
  refine core_replayComplete_of_deterministic_programInFragment wcPi [wcProc]
    (fun n p h => ?_) (fragmentFactoryWF_coreFactory M0 rfl) wTarget wcCex
    (show IConfig.Denoting M0 (.stmts _ wEnv) from ⟨by simp [wEnv, IEnv.ofStore,
      RStore.Denoting, IStore.get, IStore.ofStore, InterpLang.writesFind?_empty], rfl⟩)
    trivial ((programInFragment_iff _ _ _).2 ⟨?_, ?_⟩) ⟨rfl, fun x v h => ?_⟩ ?_ hrun hfail
  · unfold wcPi at h
    split at h <;> simp_all
  · simp [wcCex, IConfig.abs, ConfigInFragment, BlockInFragment, StmtInFragment, CmdInFragment,
      Calls.getInputExprs]
  · simp only [List.mem_singleton, forall_eq]
    refine ⟨rfl, .inr (.inl ⟨_, _, rfl, ?_⟩), by simp [wcProc, ListMap.toList],
      by simp [wcProc, ListMap.toList]⟩
    simp only [CFGInFragment, List.mem_singleton, forall_eq, CmdInFragment, TransferInFragment,
      and_true]
    exact ⟨.const default _ rfl, rfl⟩
  · simp [wEnv, IEnv.abs, InterpLang.absStore, IEnv.ofStore, IStore.get,
      IStore.ofStore, InterpLang.writesFind?_empty] at h
  · refine ⟨?_, fun n _ p ss _ hp hss => ?_, fun n _ p g _ hp hg => ?_, fun n _ p hp hb => ?_⟩
    · refine ⟨?_, ?_⟩ <;> simp only [wcCex, IConfig.abs, Config.noNondetGuards, Config.allCmds]
      · unfold Block.noNondetGuards Stmt.noNondetGuards Block.noNondetGuards
        rfl
      · unfold Block.allCmds Stmt.allCmds Block.allCmds
        rfl
    · obtain ⟨p₀, hp₀, hinst⟩ := Option.bind_eq_some_iff.1 hp
      unfold wcPi at hp₀
      split at hp₀
      · cases hp₀
        obtain ⟨-, rfl⟩ := (Procedure.instantiateTypes_of_typeArgs_nil rfl).1 hinst
        cases hss
      · cases hp₀
    · obtain ⟨p₀, hp₀, hinst⟩ := Option.bind_eq_some_iff.1 hp
      unfold wcPi at hp₀
      split at hp₀
      · cases hp₀
        obtain ⟨-, rfl⟩ := (Procedure.instantiateTypes_of_typeArgs_nil rfl).1 hinst
        cases hg
        refine ⟨CFG.allCmds_of_mem (by simp [Calls.CmdExtDeterministic, CmdDeterministic]), ?_⟩
        intro t b hb
        simp only [List.lookup] at hb
        repeat' split at hb
        all_goals (cases hb; try simp)
      · cases hp₀
    · obtain ⟨p₀, hp₀, hinst⟩ := Option.bind_eq_some_iff.1 hp
      unfold wcPi at hp₀
      split at hp₀
      · cases hp₀
        obtain ⟨-, rfl⟩ := (Procedure.instantiateTypes_of_typeArgs_nil rfl).1 hinst
        cases hb
      · cases hp₀

/-- A CFG body whose block guard `x + 1 < y` is in the fragment. -/
private def cProcIn : Procedure :=
  { wcProc with
    body := .cfg (CFG.mk "b" [("b", BasicBlock.mk [] (.condGoto e1 "b" "c" md) .empty),
      ("c", BasicBlock.mk [.cmd (.assert "fail" ffE md)] (.finish md) .empty)]) false }

/-- A CFG body whose block guard is a division, outside the fragment. -/
private def cProcOut : Procedure :=
  { wcProc with
    body := .cfg (CFG.mk "b"
      [("b", BasicBlock.mk [] (.condGoto (.eq default e4 xE) "b" "b" md) .empty)]) false }

#guard procInFragment (inFragment Core.Factory) wcProc
#guard procInFragment (inFragment Core.Factory) cProcIn
#guard !procInFragment (inFragment Core.Factory) cProcOut

end ReachFragmentTest
