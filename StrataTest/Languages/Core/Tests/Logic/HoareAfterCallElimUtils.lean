/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Transform.CallElimCorrect
import Strata.Languages.Core.Analysis.ProcedureCorrectnessProps
import StrataTest.Languages.Core.Tests.Logic.HoareUtils

/-! # Helpers shared by the call-elimination Hoare examples

`HoareAfterCallElim` and `HoareAfterCallElimPoly` prove a caller's contract on its
call-eliminated form, through `Core.CallElim.triple_coreProgram`.  The steps of those proofs
that do not depend on the program are stated here once, over the program-specific facts they
take as arguments:

* The run of the pass: `callElimRun_ok` turns a decided success flag (`runChanged`) into the
  equation `triple_coreProgram` takes, with the program the run returns (`runProgram`), and
  `body_eq_of_decl_at` reads the output body off the position the output program declares it
  at.
* The premises of `triple_coreProgram` for a body that is a single call (`call_of_mem_singleton`):
  callees with one integer input and one integer output
  (`contractEmbeddable_of_int_formals`), callees without type parameters
  (`calleeInstance_of_typeArgs_nil`), and the names of callees,
  which avoid the prefixes `testParams` reserves, since it reserves none
  (`calleeNamesNotReserved_testParams`).
* The premises of the triple `triple_coreProgram` returns: entries satisfying a contract
  precondition in a program without axioms (`axiomsBeforeProcedureDecl_of_decls_all`,
  `entry_of_contractPre`), and postconditions on one integer variable that is not a temporary
  (`intVar_of_extendsWith`).
* Integer value facts over a factory that keeps Core's functions: `gtE` and its value
  (`gt_eval_of_core_lookups`), `int.ge(x, 0)` and the contract fact it gives
  (`ge0_eval_of_core_lookups`, `nonneg_of_pre_of_core_lookups`), `int.add(x, 1)` over
  `Core.Factory` (`add_one_eval`), and the integer a `havoc` of an integer variable picks
  (`int_of_storedTy`).
-/

open Imperative

namespace Strata.HoareAfterCallElimUtils

open Strata.HoareUtils (testParams intOf ge0 v)

/-! ## The run of the pass -/

/-- The program a run of a Core pass returns, or the default program if the run fails. -/
def runProgram {ε σT : Type} (r : Except ε (Bool × Core.Program) × σT) : Core.Program :=
  match r.1 with
  | .ok (_, p') => p'
  | .error _ => default

/-- Whether a run of a Core pass succeeds and reports a change. -/
def runChanged {ε σT : Type} (r : Except ε (Bool × Core.Program) × σT) : Bool :=
  match r.1 with
  | .ok (b, _) => b
  | .error _ => Bool.false

/-- A run that succeeds and reports a change returns `true` and its program `runProgram r`. -/
theorem callElimRun_ok {ε σT : Type} (r : Except ε (Bool × Core.Program) × σT)
    (hok : runChanged r = Bool.true) :
    ∃ σ', r = (.ok (Bool.true, runProgram r), σ') := by
  rcases r with ⟨_ | ⟨b, p'⟩, σ'⟩
  · simp [runChanged] at hok
  · simp only [runChanged] at hok
    subst hok
    exact ⟨σ', rfl⟩

/-- **The output body at a known position.**  When the output program `out` has its last
    declaration, at position `i`, be `proc` with the body `tgt`, the body `ss'` that
    `triple_coreProgram` finds at a position `k + i` of `out` is `tgt`. -/
theorem body_eq_of_decl_at {out : Core.Program} {i k : Nat} {proc : Core.Procedure}
    {md : MetaData Core.Expression} {tgt ss' : Core.Statements} {opq : Bool}
    (hlen : out.decls.length = i + 1)
    (hdecl : out.decls[i]? = some (.proc { proc with body := .structured tgt opq } md))
    (hd : out.decls[k + i]? = some (.proc { proc with body := .structured ss' opq } md)) :
    ss' = tgt := by
  have hk : k = 0 := by
    have hlt : k + i < out.decls.length := by
      rcases Nat.lt_or_ge (k + i) out.decls.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hd
        cases hd
    omega
  subst hk
  rw [Nat.zero_add, hdecl] at hd
  simp only [Option.some.injEq, Core.Decl.proc.injEq] at hd
  exact (Imperative.Body.structured.inj (congrArg (·.body) hd.1)).1.symm

/-! ## A body that is a single call -/

/-- The only call of the body `call N(args0)` is that call. -/
theorem call_of_mem_singleton {N : String} {T : Option (List Core.Expression.Ty)}
    {args0 : List (CallArg Core.Expression)} {md0 : MetaData Core.Expression} {n : String}
    {tyArgs : Option (List Core.Expression.Ty)} {args : List (CallArg Core.Expression)}
    {md : MetaData Core.Expression}
    (hc : CmdExt.call n tyArgs args md ∈ Core.stmtsCmds [Core.Statement.call N T args0 md0]) :
    n = N ∧ tyArgs = T ∧ args = args0 ∧ md = md0 := by
  simp only [Core.stmtsCmds, Core.stmtCmds, List.mem_singleton, CmdExt.call.injEq,
    List.append_nil] at hc
  exact hc

/-- The callee instance of a call at no type arguments to a procedure `P` of `p` without type
    parameters is `P` with an abstract body. -/
theorem calleeInstance_of_typeArgs_nil {p : Core.Program} {N : String} {P proc : Core.Procedure}
    (hfind : p.findProcByString? N = some P) (hty : P.header.typeArgs = []) (S : Lambda.Subst)
    (hf : Core.Program.Procedure.find? p ⟨N, ()⟩ = some proc) :
    Core.CallElim.calleeInstance proc [] S = { P with body := .abstract } := by
  have hp : proc = P :=
    Option.some.inj ((Core.Program.Procedure.find?_iff_findProcByString?.1 hf).symm.trans hfind)
  subst hp
  exact Core.CallElim.calleeInstance_of_instantiate S
    ((Core.Procedure.instantiateTypes_of_typeArgs_nil (proc := { proc with body := .abstract })
      hty).2 ⟨rfl, rfl⟩) rfl

/-- The body `call N(args0)` meets `CalleeFormalsNotReserved` under `callElimPrefix` when no
    formal of the procedure `P` that `p` finds as `N` starts with `callElimPrefix`. -/
theorem calleeFormalsNotReserved_of_singleton {p : Core.Program} {N : String}
    {T : Option (List Core.Expression.Ty)} {args0 : List (CallArg Core.Expression)}
    {md0 : MetaData Core.Expression} {P : Core.Procedure}
    (hfind : p.findProcByString? N = some P)
    (hnr : (P.header.inputs.keys ++ P.header.outputs.keys).all
      (fun x => !Core.CallElim.callElimPrefix.toList.isPrefixOf x.name.toList) = Bool.true) :
    Core.CallElim.CalleeFormalsNotReserved Core.CallElim.callElimPrefix p
      [Core.Statement.call N T args0 md0] := by
  intro n tyArgs args md hc proc hf x hx hres
  obtain ⟨rfl, -, -, -⟩ := call_of_mem_singleton hc
  obtain rfl : proc = P :=
    Option.some.inj ((Core.Program.Procedure.find?_iff_findProcByString?.1 hf).symm.trans hfind)
  have h := List.all_eq_true.1 hnr x hx
  rw [hres] at h
  exact absurd h (by decide)

/-- A callee instance with one integer input and one integer output meets what the gate at
    `testParams` needs of it. -/
theorem contractEmbeddable_of_int_formals {q : Core.Procedure}
    (hin : ListMap.values q.header.inputs = [.int])
    (hout : ListMap.values q.header.outputs = [.int]) :
    Core.Procedure.ContractEmbeddable testParams.declaredFuncs q where
  preOps := fun _ _ _ _ => rfl
  postOps := fun _ _ _ _ => rfl
  ground := by
    rw [hin, hout]
    intro T hT
    simp only [List.mem_singleton, or_self] at hT
    subst hT
    rfl

/-- No name starts with a prefix `testParams` reserves, since it reserves none. -/
theorem calleeNamesNotReserved_testParams (p : Core.Program) (ss : Core.Statements) :
    Core.CallElim.CalleeNamesNotReserved testParams p ss :=
  fun _ _ _ _ _ _ _ =>
    ⟨fun _ _ _ h => by simp [testParams] at h, fun _ _ _ _ _ _ h => by simp [testParams] at h⟩

/-! ## The triple `triple_coreProgram` returns -/

/-- No axiom or `distinct` declaration precedes any procedure of a program that declares none. -/
theorem axiomsBeforeProcedureDecl_of_decls_all {p : Core.Program}
    (h : p.decls.all (fun d => match d with
      | .ax _ _ | .distinct _ _ _ => false
      | _ => true) = Bool.true) (n : String) (ρ : Env Core.Expression) :
    Core.Specification.AxiomsBeforeProcedureDecl n p ρ :=
  Core.Specification.axiomsBeforeProcedureDecl_of_noAxioms
    (List.all_eq_true.2 fun d hd =>
      List.all_eq_true.1 h d ((List.takeWhile_sublist _).subset hd)) ρ

/-- An entry satisfying `proc`'s contract precondition over `F`, in a program without axioms
    before its procedures, is an entry `triple_coreProgram` admits: over `F`, meeting the axioms,
    typing the formals, and binding nothing else. -/
theorem entry_of_contractPre {p : Core.Program} {F : Lambda.Factory Core.CoreLParams}
    {proc : Core.Procedure} {ss : Core.Statements}
    (hax : ∀ n ρ, Core.Specification.AxiomsBeforeProcedureDecl n p ρ) (ρ : Env Core.Expression)
    (hpre : Core.Logic.Hoare.Procedure.contractPre F proc ρ) :
    ρ.factory.factory = F ∧
      (∀ n tyArgs args md, CmdExt.call n tyArgs args md ∈ Core.stmtsCmds ss →
        ∀ σ, Core.Specification.AxiomsBeforeProcedureDecl n p ⟨σ, ρ.factory⟩) ∧
      Core.Logic.Hoare.Procedure.inputAsPredicate proc ρ ∧
      Core.Logic.Hoare.Procedure.outputAsPredicate proc ρ ∧
      Core.Logic.Hoare.Procedure.oldInoutAsPredicate proc ρ ∧
      Core.Logic.Hoare.Procedure.entryScopeAsPredicate proc ρ :=
  ⟨hpre.2.1, fun n _ _ _ _ _ => hax n _, hpre.2.2.2.1, hpre.2.2.2.2.1, hpre.2.2.1, hpre.2.2.2.2.2⟩

/-- A postcondition "the runtime functions are `F`, and `x` holds an integer meeting `P`" on a
    variable `x` that is not a temporary of call elimination under the prefix `pfx` holds before the
    temporaries are dropped when it holds after. -/
theorem intVar_of_extendsWith {F : Lambda.Factory Core.CoreLParams} {x : Core.Expression.Ident}
    {P : Int → Prop} {pfx : String} (hx : ¬ Core.CallElim.isReserved pfx x)
    {ρ ρ' : Env Core.Expression}
    (hext : Imperative.Env.ExtendsWith (Core.CallElim.isReserved pfx) ρ ρ')
    (h : ρ'.factory.factory = F ∧ ∃ j, ρ'.store x = some (intOf ρ'.factory j) ∧ P j) :
    ρ.factory.factory = F ∧ ∃ j, ρ.store x = some (intOf ρ.factory j) ∧ P j := by
  obtain ⟨hp, j, hr', hj⟩ := h
  have hf := hext.1.symm
  refine ⟨show ρ.factory.factory = _ by rw [← hf]; exact hp, j, ?_, hj⟩
  rw [← (Imperative.Env.ExtendsWith.store_eq_of_not hext hx), hr', hf]

/-! ## Integer value facts -/

/-- `int.gt(a, b)`. -/
abbrev gtE (a b : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc Core.intGtOp a) b

/-- With `a ↦ i` and `b` evaluating to `j`, under a factory whose functions keep Core's,
    `int.gt(a, b)` evaluates to `i > j`. -/
theorem gt_eval_of_core_lookups {F : Lambda.Factory Core.CoreLParams}
    (hF : ∀ {n : String} {fn : Lambda.LFunc Core.CoreLParams},
      Core.Factory[n]? = some fn → F[n]? = some fn)
    {f : Core.Expression.Factory} (hf : f.factory = F) {σ : Core.CoreStore}
    {a : Core.Expression.Ident} {b : Core.Expression.Expr} {i j : Int}
    (ha : σ a = some (intOf f i)) (hb : Core.Expression.eval f σ b = some (intOf f j)) :
    Core.Expression.eval f σ (gtE (v a) b) =
      some (Lambda.SemValue.ofBool f.model.tcInterp (decide (i > j))) :=
  Core.eval_intGt (hf ▸ hF Core.coreFactory_intGt) (Core.eval_fvar_int f ha) hb

/-- With `x ↦ k`, under a factory whose functions keep Core's, `int.ge(x, 0)` evaluates to
    `k ≥ 0`. -/
theorem ge0_eval_of_core_lookups {F : Lambda.Factory Core.CoreLParams}
    (hF : ∀ {n : String} {fn : Lambda.LFunc Core.CoreLParams},
      Core.Factory[n]? = some fn → F[n]? = some fn)
    {f : Core.Expression.Factory} (hf : f.factory = F) {σ : Core.CoreStore}
    {x : Core.Expression.Ident} {k : Int} (hx : σ x = some (intOf f k)) :
    Core.Expression.eval f σ (ge0 x) =
      some (Lambda.SemValue.ofBool f.model.tcInterp (decide (k ≥ 0))) :=
  Core.eval_intGe (hf ▸ hF Core.coreFactory_intGe) (Core.eval_fvar_int f hx)
    (Core.eval_intConst f σ 0)

/-- `HoareUtils.nonneg_of_pre`, over a factory whose functions keep Core's. -/
theorem nonneg_of_pre_of_core_lookups {F : Lambda.Factory Core.CoreLParams}
    (hF : ∀ {n : String} {fn : Lambda.LFunc Core.CoreLParams},
      Core.Factory[n]? = some fn → F[n]? = some fn)
    {proc : Core.Procedure} {ρ : Env Core.Expression} {x : Core.Expression.Ident}
    (h : Core.Logic.Hoare.Procedure.contractPre F proc ρ)
    (hwf : WellFormedStore ρ.store ρ.factory)
    (hx : (x, Lambda.LMonoTy.int) ∈ proc.header.inputs.toList)
    (hpre : ∀ lc ∈ proc.spec.preconditions.toList, lc.2.expr = ge0 x)
    (hne : proc.spec.preconditions.toList ≠ []) :
    ∃ k, ρ.store x = some (intOf ρ.factory k) ∧ 0 ≤ k := by
  obtain ⟨hreq, hp, _, hin, -⟩ := h
  obtain ⟨k, hk⟩ := Core.Logic.Hoare.Procedure.inputAsPredicate_int hwf hin x hx
  obtain ⟨⟨l, c⟩, hmem⟩ := List.exists_mem_of_ne_nil _ hne
  rcases hreq l c hmem ⟨fun _ => False⟩ with ⟨_, he⟩ | ⟨hnf, _⟩
  · change Core.Expression.eval ρ.factory ρ.store c.expr = some (HasBool.ttVal ρ.factory) at he
    rw [hpre _ hmem, ge0_eval_of_core_lookups hF hp hk] at he
    exact ⟨k, hk, of_decide_eq_true (Lambda.SemValue.ofBool_injective (Option.some.inj he))⟩
  · exact absurd hp hnf

/-- With `x ↦ k` under a factory over `Core.Factory`, `int.add(x, 1)` evaluates to `k + 1`. -/
theorem add_one_eval {f : Core.Expression.Factory} (hf : f.factory = Core.Factory)
    {σ : Core.CoreStore} {x : Core.Expression.Ident} {k : Int}
    (hx : σ x = some (intOf f k)) :
    Core.Expression.eval f σ
        (.app Core.valueLoc (.app Core.valueLoc Core.intAddOp (v x)) (.intConst Core.valueLoc 1)) =
      some (intOf f (k + 1)) :=
  Core.eval_intAdd (hf ▸ Core.coreFactory_intAdd) (Core.eval_fvar_int f hx)
    (Core.eval_intConst f σ 1)

/-- A value of the type of an integer is an integer. -/
theorem int_of_storedTy {f : Core.Expression.Factory} {σ : Core.CoreStore}
    {x : Core.Expression.Ident} {j : Int} {w : Core.Expression.Val}
    (hx : σ x = some (intOf f j)) (h : HasVal.valueOfStoredTy (P := Core.Expression) f σ x w) :
    ∃ k, w = intOf f k := by
  obtain ⟨prev, ty, hprev, ⟨-, hty₁⟩, ⟨htc, hty₂⟩⟩ := h
  rw [hx] at hprev
  cases hprev
  have hs : w.sort.toMonoTy = .int := Option.some.inj (hty₂.symm.trans hty₁)
  obtain ⟨k, hk⟩ := Lambda.SemValue.exists_ofInt hs
  exact ⟨k, by rw [hk]; change Lambda.SemValue.ofInt w.tc k = _; rw [htc]⟩

end Strata.HoareAfterCallElimUtils
