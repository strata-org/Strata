/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import all Strata.DL.Lambda.LExprEvalSound
meta import all Strata.DL.Lambda.LExprEval
meta import Strata.DL.Lambda.IntBoolFactory
meta import StrataTest.DL.Lambda.RenamingFixtures

set_option allowUnsafeReducibility true

attribute [local semireducible]
  Lambda.LExpr.LExpr.getVars Lambda.LExpr.getOps Lambda.LExpr.getConsts
  Lambda.LExpr.collectFvarNames Lambda.LExpr.hasAbs Lambda.LExpr.hasBVar Lambda.LExpr.size
  Lambda.LExpr.eraseTypes Lambda.LExpr.freeVars Lambda.LExpr.substK Lambda.LExpr.liftBVars
  Lambda.LExpr.betaReduceK Lambda.LExpr.bvarUsed Lambda.LExpr.maxBvarMultiplicity
  Lambda.LExpr.noBetaRedex Lambda.LExpr.fullyAnnotated Lambda.LExpr.varClose
  Lambda.LExpr.lcAt Lambda.LExpr.substFvar Lambda.LExpr.substFvarLifting
  Lambda.LExpr.substFvars.substFvarsAux Lambda.LExpr.substFvarsBy
  Lambda.LExpr.substOps.substOpsAux Lambda.LExpr.substFvarsLifting.go
  Lambda.LExpr.replaceUserProvidedType Lambda.LExpr.allUserProvidedTypes
  Lambda.LExpr.binderAnnotations Lambda.LExpr.fvarAnnotations Lambda.LExpr.annotateFvars
  Lambda.LExpr.mapFvarNames Lambda.LExpr.opAnnots

---------------------------------------------------------------------

meta section
namespace Lambda
open Std (ToFormat Format format)

namespace LExpr
---------------------------------------------------------------------

section EvalTest

open LTy.Syntax LExpr.SyntaxMono
open Std (ToFormat Format format)

/-
Each test is a pair of
1. Lambda.LExpr.eval invocation, and
2. Its equivalent Lambda.LExpr.Step version.
-/

-- A helper tactic for proving 'isValue e = b'.
macro "discharge_isValue": tactic => `(tactic|
    conv =>
      lhs; reduce; unfold isValue; reduce; unfold isValue
  )
-- Take a small step.
macro "take_step": tactic => `(tactic |
    (conv => lhs; reduce) <;> apply ReflTrans.step
  )
-- Finish taking small steps!
macro "take_refl": tactic => `(tactic |
    (conv => lhs; reduce) <;> apply ReflTrans.refl
  )
-- Do beta reduction.
macro "reduce_beta": tactic => `(tactic |
    apply Step.beta <;> discharge_isValue
  )
-- A helper tactic to exhibit an instance of Metadata (which is Unit)
macro "inhabited_metadata": tactic => `(tactic |
    solve | (simp; apply ())
  )
-- Solve equaliy goals
macro "discharge_eq" : tactic => `(tactic |
  solve | simp[eql, eqModuloMeta, LExpr.eraseMetadata,
  LExpr.replaceMetadata, BEq.beq, LExpr.beq])

private abbrev TestParams : LExprParams := ⟨Unit, Unit⟩

private instance : Coe String TestParams.Identifier where
  coe s := Identifier.mk s ()


/- Test cases -/

structure TestCase where
  -- Input state
  σ: LState TestParams
  -- Input expression
  e: LExprM TestParams
  -- Reduced output
  e_out: LExprM TestParams
  -- Number of evaluation steps
  n : Nat := 100

def TestCase.new (σ : LState TestParams) (e e_out : LExprM TestParams) (n := 100) : TestCase :=
  { σ, e, e_out, n }

def check (t:TestCase) := (Lambda.LExpr.evalWithLState t.n t.σ t.e).fst == t.e_out

/-- The two kinds of propositions we would like to test! -/
abbrev steps_well (t:TestCase):Prop :=
  Lambda.StepStar (Tbase:=TestParams)
    t.σ.config.factory (Scopes.toEnv t.σ.state) t.e t.e_out

abbrev stuck (t:TestCase):Prop :=
  ∀ eres, ¬ Lambda.Step (Tbase:=TestParams)
    t.σ.config.factory (Scopes.toEnv t.σ.state) t.e eres


-- For Unit metadata, replaceMetadata with (fun _ => ()) is the identity
private theorem replaceMetadata_unit_id :
    ∀ (e : LExprM TestParams), e.replaceMetadata (fun _ => ()) = e := by
  intro e
  induction e with
  | const m c => simp [LExpr.replaceMetadata]
  | op m o ty => simp [LExpr.replaceMetadata]
  | bvar m i => simp [LExpr.replaceMetadata]
  | read m n ty => simp [LExpr.replaceMetadata]
  | abs m n ty e ih => simp [LExpr.replaceMetadata, ih]
  | quant m k n ty tr e ih_tr ih_e => simp [LExpr.replaceMetadata, ih_tr, ih_e]
  | app m e1 e2 ih1 ih2 => simp [LExpr.replaceMetadata, ih1, ih2]
  | ite m c t f ih_c ih_t ih_f => simp [LExpr.replaceMetadata, ih_c, ih_t, ih_f]
  | eq m e1 e2 ih1 ih2 => simp [LExpr.replaceMetadata, ih1, ih2]

-- For Unit metadata, eraseMetadata is the identity function
private theorem eraseMetadata_id_unit (e : LExprM TestParams) : e.eraseMetadata = e :=
  replaceMetadata_unit_id e

-- For Unit metadata, eraseMetadata equality implies structural equality
theorem eraseMetadata_eq_of_unit {e1 e2 : LExprM TestParams}
    (h : e1.eraseMetadata = e2.eraseMetadata) : e1 = e2 := by
  rw [eraseMetadata_id_unit e1, eraseMetadata_id_unit e2] at h; exact h

private theorem initState_wf : FactoryWF (LState.init : LState TestParams).config.factory := by
  constructor; intro lf hmem; simp [LState.init, EvalConfig.init] at hmem

-- Prove `steps_well t` via `eval_StepStar` using `t.n` evaluation steps.
macro "prove_steps_well" t:ident wf:ident : tactic =>
  `(tactic| (
    have h := eval_StepStar ($t).σ.config.factory (Scopes.toEnv ($t).σ.state)
      ($t).e ($t).e_out ($t).n $wf (by native_decide)
    obtain ⟨e', h_step, h_eM⟩ := h
    cases eraseMetadata_eq_of_unit h_eM; exact h_step))


-------------------------------- Tests ------------------------------

def test1 := TestCase.new
  ({Lambda.LState.init with state := [[("m", (mty[int → int], esM[_minit]))]] })
  (esM[λ (if (%0 == #1) then #10 else (m %0))])
  (esM[λ (if (%0 == #1) then #10 else (_minit %0))])

/--
info: true
-/
#guard_msgs in
#eval (check test1)

example: steps_well test1 := by prove_steps_well test1 initState_wf


def test2 := TestCase.new
  { LState.init with state := [[("x", (mty[int], esM[#32]))]] }
  esM[((λ (if (%0 == #23) then #17 else #42)) (x : int))]
  esM[#42]

/--
info: true
-/
#guard_msgs in
#eval (check test2)

example: steps_well test2 := by prove_steps_well test2 initState_wf


def test3 := TestCase.new
  ∅
  esM[(f #true)]
  esM[(f #true)]

/--
info: true
-/
#guard_msgs in
#eval check test3

example: stuck test3 := by
  intros e H
  contradiction


def test4 := TestCase.new
  { LState.init with state :=
      [[("m", (none, esM[(λ (minit %0))]))], -- most recent scope
      [("m", (none, (.intConst () 12)))]] }
  esM[((λ (if (%0 == #23) then #17 else (m %0)) #24))]
  esM[(minit #24)]

/--
info: true
-/
#guard_msgs in
#eval check test4

example: steps_well test4 := by prove_steps_well test4 initState_wf


def test5 := TestCase.new
  { LState.init with state := [[("m", (none, esM[minit]))]] }
  esM[((λ (if (%0 == #23) then #17 else (m %0))) #24)]
  esM[(minit #24)]

/--
info: true
-/
#guard_msgs in
#eval check test5

example: steps_well test5 := by prove_steps_well test5 initState_wf


def test6 := TestCase.new
  ∅
  esM[if #true then x else y]
  esM[x]

/--
info: true
-/
#guard_msgs in
#eval check test6

example: steps_well test6 := by prove_steps_well test6 initState_wf


-- Ill-formed `abs` is returned as-is in this Curry style...
def test7 := TestCase.new
  ∅
  esM[(λ %1)]
  esM[(λ %1)]

/--
info: true
-/
#guard_msgs in
#eval check test7

example: stuck test7 := by
  intros e H
  contradiction

-- An open redex whose body has a binder: the argument `%0` is lifted under the quantifier,
-- so the result refers to the same variable, and the quantifier does not capture it.
#guard (LExpr.eval 100 (LState.init : LState TestParams).config.factory
  (fun _ => none : Env TestParams)
  esM[((λ (∀ %1)) %0)]).fst == esM[(∀ %1)]


/- Tests for evaluation of BuiltInFunctions. -/

open LTy.Syntax

-- Prove LFuncWF for each individual test function
private def testFuncs : Array (LFunc TestParams) :=
  #[{ name := "Int.Add",
      inputs := [("x", mty[int]), ("y", mty[int])],
      output := mty[int],
      concreteEval := some (fun _e _ args => match args with
                        | [e1, e2] =>
                          let e1i := LExpr.denoteInt e1
                          let e2i := LExpr.denoteInt e2
                          match e1i, e2i with
                          | some x, some y => .some (.intConst e1.metadata (x + y))
                          | _, _ => .none
                        | _ => .none) },
    { name := "Int.Div",
      inputs := [("x", mty[int]), ("y", mty[int])],
      output := mty[int],
      concreteEval :=  some (fun _e _ args => match args with
                          | [e1, e2] =>
                            let e1i := LExpr.denoteInt e1
                            let e2i := LExpr.denoteInt e2
                            match e1i, e2i with
                            | some x, some y =>
                              if y == 0 then .none
                              else .some (.intConst e1.metadata (x / y))
                            | _, _ => .none
                          | _ => .none) },
    { name := "Int.Neg",
      inputs := [("x", mty[int])],
      output := mty[int],
      concreteEval :=  some (fun _e _ args => match args with
                              | [e1] =>
                                let e1i := LExpr.denoteInt e1
                                match e1i with
                                | some x => .some (.intConst e1.metadata (- x))
                                | _ => .none
                              | _ => .none) },

    { name := "IntAddAlias",
      attr := #[.inline],
      inputs := [("x", mty[int]), ("y", mty[int])],
      output := mty[int],
      body := some esM[((~Int.Add x) y)]
    },

    { name := "Int.Add3",
      inputs := [("x", mty[int]), ("y", mty[int]), ("z", mty[int])],
      output := mty[int],
      concreteEval := some (fun _e _ args => match args with
                        | [e1, e2, e3] =>
                          let e1i := LExpr.denoteInt e1
                          let e2i := LExpr.denoteInt e2
                          let e3i := LExpr.denoteInt e3
                          match e1i, e2i, e3i with
                          | some x, some y, some z =>
                            .some (.intConst e1.metadata (x + y + z))
                          | _, _, _ => .none
                        | _ => .none) }]

private def testBuiltIn : @Factory TestParams := .ofArray testFuncs

private def testState : LState TestParams :=
  { (LState.init : LState TestParams) with
    config := { (LState.init : LState TestParams).config with factory := testBuiltIn } }

-- For Unit metadata, List.map eraseMetadata is identity
private theorem list_eraseMetadata_id_unit :
    ∀ (l : List (LExprM TestParams)), l.map LExpr.eraseMetadata = l := by
  intro l; induction l with
  | nil => rfl
  | cons h t ih => simp only [List.map, ih]; rw [eraseMetadata_id_unit]

-- concreteEval_eraseMetadata is trivial when eraseMetadata is the identity
private theorem concreteEval_eraseMetadata_of_unit
    {f : LFunc TestParams} :
    ∀ ceval, f.concreteEval = some ceval →
      ∀ md1 md2 opTy (args1 args2 : List (LExprM TestParams)) res1,
        args1.map LExpr.eraseMetadata = args2.map LExpr.eraseMetadata →
        ceval md1 opTy args1 = some res1 →
        ∃ res2, ceval md2 opTy args2 = some res2 ∧
          LExpr.eraseMetadata res1 = LExpr.eraseMetadata res2 := by
  intro ceval hceval md1 md2 opTy args1 args2 res1 hargs heval
  rw [list_eraseMetadata_id_unit, list_eraseMetadata_id_unit] at hargs
  subst hargs
  -- md1 = md2 = () since both are Unit
  have : md1 = md2 := Subsingleton.elim md1 md2
  subst this
  exact ⟨res1, heval, rfl⟩

-- Tactic to prove concreteEval_argmatch for concrete functions
macro "prove_ceval_argmatch" : tactic => `(tactic|
  (intro fn md _ args res h1 h2;
   first
   | (simp only [Strata.DL.Util.Func.mk.injEq] at h1
      obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := h1
      revert h2; match args with
      | [] => simp | [_] => simp | [_, _] => simp
      | [_, _, _] => simp | _ :: _ :: _ :: _ :: _ => simp)
   | simp at h1))

-- Tactic to prove concreteEval_freeVars for concrete test functions:
-- either the function has no concreteEval (contradiction), or its concrete
-- evaluator only produces results whose free variables come from an argument
-- (constants contribute none; `.eq`/identity terms reuse an argument subterm).
macro "prove_ceval_freeVars" : tactic => `(tactic|
  (intro ceval hce md _ args res hres z hz
   simp only [Option.some.injEq, reduceCtorEq] at hce
   all_goals (
     subst hce
     simp only [] at hres
     repeat' split at hres
     all_goals (
       first
       | simp only [reduceCtorEq] at hres
       | (injection hres with hres'
          subst hres'
          simp only [LExpr.intConst, LExpr.getVars_const, LExpr.getVars_eq, List.append_nil,
            List.nil_append, List.not_mem_nil, List.mem_append, List.mem_singleton] at hz
          all_goals (refine ⟨_, ?_, hz⟩; simp))))))

private theorem each_testFunc_wf : ∀ lf, lf ∈ testFuncs → LFuncWF lf := by
  intro lf hmem; simp only [testFuncs, beq_iff_eq, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl <;> exact {
    arg_nodup := by decide, body_or_concreteEval := by decide
    typeArgs_nodup := by decide, inputs_typevars_in_typeArgs := by decide
    output_typevars_in_typeArgs := by decide
    body_freevars := by decide, precond_freevars := by decide
    concreteEval_eraseMetadata := concreteEval_eraseMetadata_of_unit
    concreteEval_argmatch := by prove_ceval_argmatch
    concreteEval_freeVars := by prove_ceval_freeVars }

-- Well-formedness of testBuiltIn factory
private theorem testBuiltIn_wf : FactoryWF testBuiltIn := by
  constructor; intro lf hmem
  exact each_testFunc_wf lf (FactoryG.ofArray_mem hmem)

-- Well-formedness of testState's factory.
private theorem testState_wf : FactoryWF testState.config.factory :=
  testBuiltIn_wf

def test8 := TestCase.new
  testState
  esM[((~IntAddAlias #20) #30)]
  esM[(#50)]

/--
info: true
-/
#guard_msgs in
#eval check test8

example: steps_well test8 := by prove_steps_well test8 testState_wf

def test9 := TestCase.new
  testState
  esM[((~IntAddAlias #20) x)]
  esM[((~Int.Add #20) x)]

/--
info: true
-/
#guard_msgs in
#eval check test9

example: steps_well test9 := by prove_steps_well test9 testState_wf

-- A sanity check that confirms the parse tree of λλ x y
/-- info: true -/
#guard_msgs in
#eval esM[(λλ (~Int.Add %1) %0)] = esM[((λ(λ (~Int.Add %1))) %0)]


def test10 := TestCase.new
  LState.init
  esM[(( ((λ(λ ((~Int.Add %1) %0)))) ((λ ((~Int.Add %0) #100)) #5)) x)]
  esM[((~Int.Add ((~Int.Add #5) #100)) x)]

/--
info: true
-/
#guard_msgs in
#eval check test10

-- The small step semantics of this example will stuck in the middle because
-- 'Int.Add %0 100' cannot be evaluated because the definition of Int.Add is
-- not available in LState.init .

example: steps_well test10 := by prove_steps_well test10 initState_wf


def test11 := TestCase.new
  testState
  esM[((~Int.Add #20) #30)]
  esM[#50]

/--
info: true
-/
#guard_msgs in
#eval check test11

example: steps_well test11 := by prove_steps_well test11 testState_wf


def test12 := TestCase.new
  testState
  esM[((((λ(λ (~Int.Add %1) %0))) ((λ ((~Int.Add %0) #100)) #5)) x)]
  esM[((~Int.Add #105) x)]

/--
info: true
-/
#guard_msgs in
#eval check test12

example: steps_well test12 := by prove_steps_well test12 testState_wf

/-- info: false -/
#guard_msgs in
#eval LExpr.isValue testState.config.factory esM[((~Int.Add #100) #200)]

/-- info: true -/
#guard_msgs in
#eval LExpr.isValue testState.config.factory esM[(~Int.Add #100)]


def test13 := TestCase.new
  testState
  esM[( ((λ(λ (#f %1) %0) #20)) ((λ (~Int.Neg %0)) #5))]
  esM[((#f #20) #-5)]

/--
info: true
-/
#guard_msgs in
#eval check test13

-- The small step semantics of this example will stuck in the middle because
-- '(#f 20) e' cannot be evaluated because the definition of #f is
-- not available.

example: steps_well test13 := by prove_steps_well test13 testState_wf


def test14 := TestCase.new
  testState
  esM[( ((λ(λ (~Int.Add %1) %0)) #20) ((λ (~Int.Neg %0)) x))]
  esM[((~Int.Add #20) (~Int.Neg x))]

/--
info: true
-/
#guard_msgs in
#eval check test14

example: steps_well test14 := by prove_steps_well test14 testState_wf

-- The result stops at (.. ((λ (~Int.Neg %0)) x)) because definition of
-- x is not available.
-- Partial reduction: stops before (~Int.Neg x) is evaluated (x unavailable).
-- This can't use prove_steps_well because no finite n produces this exact partial result.
example: steps_well { test14 with e_out := esM[((~Int.Add #20) ((λ (~Int.Neg %0)) x))] } := by
  unfold steps_well Scopes.toEnv test14
  take_step; apply Step.reduce_1; inhabited_metadata; reduce_beta
  take_step; apply Step.reduce_1; inhabited_metadata; reduce_beta
  take_refl


def test15 := TestCase.new
  testState
  esM[((~Int.Add #20) (~Int.Neg x))]
  esM[((~Int.Add #20) (~Int.Neg x))]

/--
info: true
-/
#guard_msgs in
#eval check test15

-- TODO: stuck test15 — (~Int.Neg x) can't be evaluated since x is unresolvable

def test16 := TestCase.new
  testState
  esM[((~Int.Add x) (~Int.Neg #30))]
  esM[((~Int.Add x) #-30)]

/--
info: true
-/
#guard_msgs in
#eval check test16

example: steps_well test16 := by prove_steps_well test16 testState_wf

def test17 := TestCase.new
  testState
  esM[((λ %0) ((~Int.Add #20) #30))]
  esM[(#50)]

/--
info: true
-/
#guard_msgs in
#eval check test17

example: steps_well test17 := by prove_steps_well test17 testState_wf

def test18 := TestCase.new
  testState
  esM[((~Int.Div #300) ((~Int.Add #2) #1))]
  esM[(#100)]

/--
info: true
-/
#guard_msgs in
#eval check test18

example: steps_well test18 := by prove_steps_well test18 testState_wf

def test19 := TestCase.new
  testState
  esM[((~Int.Add #3) (~Int.Neg #3))]
  esM[(#0)]

/--
info: true
-/
#guard_msgs in
#eval check test19


example: steps_well test19 := by prove_steps_well test19 testState_wf

def test20 := TestCase.new
  testState
  esM[((~Int.Add (~Int.Neg #3)) #3)]
  esM[(#0)]

/--
info: true
-/
#guard_msgs in
#eval check test20

example: steps_well test20 := by prove_steps_well test20 testState_wf

def test21 := TestCase.new
  testState
  esM[((~Int.Div #300) ((~Int.Add #3) (~Int.Neg #3)))]
  esM[((~Int.Div #300) #0)]

/-- info: true -/
#guard_msgs in
#eval check test21

example: steps_well test21 := by prove_steps_well test21 testState_wf

def test22 := TestCase.new
  testState
  esM[((~Int.Div x) ((~Int.Add #2) #1))]
  esM[((~Int.Div x) #3)]

/-- info: true -/
#guard_msgs in
#eval check test22

example: steps_well test22 := by prove_steps_well test22 testState_wf

def test23 := TestCase.new
  testState
  esM[((~Int.Le ((~Int.Div #300) ((~Int.Add #2) #1))) x)]
  esM[((~Int.Le #100) x)]

/-- info: true -/
#guard_msgs in
#eval check test23

example: steps_well test23 := by prove_steps_well test23 testState_wf

def test24 := TestCase.new
  testState
  esM[((~Int.Le ((~Int.Div #300) ((~Int.Add #2) y))) x)]
  esM[((~Int.Le ((~Int.Div #300) ((~Int.Add #2) y))) x)]

/-- info: true -/
#guard_msgs in
#eval check test24

-- TODO: stuck test24 — Int.Le not in factory, y unresolvable

def test25 := TestCase.new
  testState
  esM[((~Int.Div x) x)]
  esM[((~Int.Div x) x) ]

/-- info: true -/
#guard_msgs in
#eval check test25

-- TODO: stuck test25 — x is unresolvable

-- Ternary function applied through a state variable.

private def testStateFV : LState TestParams :=
  { testState with state := [[("f", (none, esM[~Int.Add3]))]] }

private theorem testStateFV_wf : FactoryWF testStateFV.config.factory :=
  testState_wf

def test_ternary_fv := TestCase.new
  testStateFV
  esM[((((f : int → int → int → int) #10) #20) #30)]
  esM[#60]

/-- info: true -/
#guard_msgs in
#eval check test_ternary_fv

example: steps_well test_ternary_fv := by prove_steps_well test_ternary_fv testStateFV_wf

/-! ### Polymorphic function inlining: type substitution

When a polymorphic function is inlined via `expand_fn`, type variables in the
body are substituted with their concrete instantiations derived from the
operator's type annotation at the call site.
-/

-- polyEq<a>(x : a, y : a) : bool := ∀ (z : a), z == z
private def polyFuncs : Array (LFunc TestParams) :=
  #[{ name := "polyEq",
      typeArgs := ["a"],
      attr := #[.inline],
      inputs := [("x", mty[%a]), ("y", mty[%a])],
      output := mty[bool],
      body := some esM[∀ (%a): (%0 == %0)] }]

private def polyFactory : @Factory TestParams := .ofArray polyFuncs

private def polyState : LState TestParams :=
  { (LState.init : LState TestParams) with
    config := { (LState.init : LState TestParams).config with factory := polyFactory } }

private theorem polyState_wf : FactoryWF polyState.config.factory := by
  constructor; intro lf hmem
  have := FactoryG.ofArray_mem hmem
  simp only [polyFuncs, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl <;> exact {
    arg_nodup := by decide, body_or_concreteEval := by decide
    typeArgs_nodup := by decide, inputs_typevars_in_typeArgs := by decide
    output_typevars_in_typeArgs := by decide
    body_freevars := by decide, precond_freevars := by decide
    concreteEval_eraseMetadata := concreteEval_eraseMetadata_of_unit
    concreteEval_argmatch := by prove_ceval_argmatch
    concreteEval_freeVars := by prove_ceval_freeVars }

-- polyEq<bool>(#true, #false): type substitution maps %a to bool in the body
def test_poly_tysubst := TestCase.new
  polyState
  esM[(((~polyEq : bool → bool → bool) #true) #false)]
  esM[∀ (bool): (%0 == %0)]

/-- info: true -/
#guard_msgs in
#eval check test_poly_tysubst

example: steps_well test_poly_tysubst := by prove_steps_well test_poly_tysubst polyState_wf

-- polyPair<a, b>(x : a, y : b) : bool := ∀ (z : a), ∀ (w : b), z == w
-- Tests that type substitution with distinct type parameters maps correctly:
-- %a → int and %b → bool (not swapped).
private def polyPairFuncs : Array (LFunc TestParams) :=
  #[{ name := "polyPair",
      typeArgs := ["a", "b"],
      attr := #[.inline],
      inputs := [("x", mty[%a]), ("y", mty[%b])],
      output := mty[bool],
      body := some esM[∀ (%a): ∀ (%b): (%1 == %0)] }]

private def polyPairFactory : @Factory TestParams := .ofArray polyPairFuncs

private def polyPairState : LState TestParams :=
  { (LState.init : LState TestParams) with
    config := { (LState.init : LState TestParams).config with factory := polyPairFactory } }

private theorem polyPairState_wf : FactoryWF polyPairState.config.factory := by
  constructor; intro lf hmem
  have := FactoryG.ofArray_mem hmem
  simp only [polyPairFuncs, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl <;> exact {
    arg_nodup := by decide, body_or_concreteEval := by decide
    typeArgs_nodup := by decide, inputs_typevars_in_typeArgs := by decide
    output_typevars_in_typeArgs := by decide
    body_freevars := by decide, precond_freevars := by decide
    concreteEval_eraseMetadata := concreteEval_eraseMetadata_of_unit
    concreteEval_argmatch := by prove_ceval_argmatch
    concreteEval_freeVars := by prove_ceval_freeVars }

-- polyPair<int, bool>(#42, #true): %a maps to int, %b maps to bool
def test_poly_tysubst_distinct := TestCase.new
  polyPairState
  esM[(((~polyPair : int → bool → bool) #42) #true)]
  esM[∀ (int): ∀ (bool): (%1 == %0)]

/-- info: true -/
#guard_msgs in
#eval check test_poly_tysubst_distinct

example: steps_well test_poly_tysubst_distinct := by
  prove_steps_well test_poly_tysubst_distinct polyPairState_wf

/-! ### Instantiation does not depend on type variable names

Renaming the caller's type variables renames the instance and the inlined body; renaming the
callee's type parameters renames only the instance's domain. -/

private def tvA : LMonoTy := .ftvar "a"
private def tvB : LMonoTy := .ftvar "b"
private def tvC : LMonoTy := .ftvar "c"
private def tvD : LMonoTy := .ftvar "d"

open RenamingFixtures (opPair wrapPair)

-- `opId<a>(x : a) : a` and `opPair<a, b>(x : a, y : b) : bool` have no body, so a call to
-- them stays and shows its annotation; `wrapId` and `wrapPair` inline to such calls.
private def wrapId : LFunc TestParams :=
  LFuncG.mk (name := "wrapId") (typeArgs := ["a"]) (inputs := [("x", tvA)]) (output := tvA)
    (attr := #[.inline])
    (body := some (.app () (.op () "opId" (some (.arrow tvA tvA))) (.read () "x" (some tvA))))

-- `wrapPair` with its type parameters named `b` and `a`, the names a caller also uses.
private def wrapPairBA : LFunc TestParams := wrapPair () "wrapPairBA" "b" "a"

-- `phantom<a, b>(x : a) : int`, whose `b` no call determines.
private def phantom : LFunc TestParams :=
  LFuncG.mk (name := "phantom") (typeArgs := ["a", "b"]) (inputs := [("x", tvA)])
    (output := .int)

private def renameFuncs : Array (LFunc TestParams) :=
  #[LFuncG.mk (name := "opId") (typeArgs := ["a"]) (inputs := [("x", tvA)]) (output := tvA),
    opPair, wrapId, wrapPair (), wrapPairBA]

private def renameState : LState TestParams :=
  { (LState.init : LState TestParams) with
    config := { (LState.init : LState TestParams).config with
      factory := .ofArray renameFuncs } }

private def showSubst : Option Subst → Format
  | some S => format S
  | none => "none"

-- `wrapId` annotated `a → a` and `c → c`: the instance is the caller's `a`, resp. `c`.
/-- info: [[(a, a)]] -/
#guard_msgs in
#eval showSubst (wrapId.opTypeSubst (.op () "wrapId" (some (.arrow tvA tvA))))

/-- info: [[(a, c)]] -/
#guard_msgs in
#eval showSubst (wrapId.opTypeSubst (.op () "wrapId" (some (.arrow tvC tvC))))

-- `wrapPair` annotated `b → a → bool` and `d → c → bool`: two distinct types stay distinct.
/-- info: [[(a, b), (b, a)]] -/
#guard_msgs in
#eval showSubst ((wrapPair ()).opTypeSubst
                 (.op () "wrapPair" (some (.arrow tvB (.arrow tvA .bool)))))

/-- info: [[(a, d), (b, c)]] -/
#guard_msgs in
#eval showSubst ((wrapPair ()).opTypeSubst
                 (.op () "wrapPair" (some (.arrow tvD (.arrow tvC .bool)))))

-- `wrapPair` unannotated, with arguments typed `b`, `a` and `d`, `c`: the instance comes from
-- the argument types.
/-- info: [[(a, b), (b, a)]] -/
#guard_msgs in
#eval showSubst ((wrapPair ()).computeTypeSubst (.op () "wrapPair" none)
  [.read () "u" (some tvB), .read () "v" (some tvA)])

/-- info: [[(a, d), (b, c)]] -/
#guard_msgs in
#eval showSubst ((wrapPair ()).computeTypeSubst (.op () "wrapPair" none)
  [.read () "u" (some tvD), .read () "v" (some tvC)])

-- `wrapPairBA`, `wrapPair` with its parameters renamed, unannotated with arguments typed `b`, `a`.
/-- info: [[(a, a), (b, b)]] -/
#guard_msgs in
#eval showSubst (wrapPairBA.computeTypeSubst (.op () "wrapPairBA" none)
  [.read () "u" (some tvB), .read () "v" (some tvA)])

-- `phantom` annotated `c → int`: its `b`, at position 1, becomes `$__callty1`.
/-- info: [[(a, c), (b, $__callty1)]] -/
#guard_msgs in
#eval showSubst (phantom.opTypeSubst (.op () "phantom" (some (.arrow tvC .int))))

-- The same with the callee's `b` renamed to `d`.
/-- info: [[(a, c), (d, $__callty1)]] -/
#guard_msgs in
#eval showSubst ({ phantom with typeArgs := ["a", "d"] }.opTypeSubst
  (.op () "phantom" (some (.arrow tvC .int))))

-- Evaluating `wrapId(y)` annotated `a → a` and `c → c` inlines `opId` at `a`, resp. `c`.
/-- info: ((~opId : (arrow a a)) (y : a)) -/
#guard_msgs in
#eval format (LExpr.evalWithLState 100 renameState
  (.app () (.op () "wrapId" (some (.arrow tvA tvA))) (.read () "y" (some tvA)))).fst

/-- info: ((~opId : (arrow c c)) (y : c)) -/
#guard_msgs in
#eval format (LExpr.evalWithLState 100 renameState
  (.app () (.op () "wrapId" (some (.arrow tvC tvC))) (.read () "y" (some tvC)))).fst

-- Evaluating `wrapPair(u, v)` annotated `b → a → bool` and `d → c → bool`.
/-- info: ((~opPair : (arrow b (arrow a bool))) (u : b) (v : a)) -/
#guard_msgs in
#eval format (LExpr.evalWithLState 100 renameState
  (.app () (.app () (.op () "wrapPair" (some (.arrow tvB (.arrow tvA .bool))))
    (.read () "u" (some tvB))) (.read () "v" (some tvA)))).fst

/-- info: ((~opPair : (arrow d (arrow c bool))) (u : d) (v : c)) -/
#guard_msgs in
#eval format (LExpr.evalWithLState 100 renameState
  (.app () (.app () (.op () "wrapPair" (some (.arrow tvD (.arrow tvC .bool))))
    (.read () "u" (some tvD))) (.read () "v" (some tvC)))).fst

-- `wrapPairBA`, `wrapPair` with its parameters renamed, inlines to the same body.
/-- info: ((~opPair : (arrow b (arrow a bool))) (u : b) (v : a)) -/
#guard_msgs in
#eval format (LExpr.evalWithLState 100 renameState
  (.app () (.app () (.op () "wrapPairBA" (some (.arrow tvB (.arrow tvA .bool))))
    (.read () "u" (some tvB))) (.read () "v" (some tvA)))).fst

/-- info: ((~opPair : (arrow d (arrow c bool))) (u : d) (v : c)) -/
#guard_msgs in
#eval format (LExpr.evalWithLState 100 renameState
  (.app () (.app () (.op () "wrapPairBA" (some (.arrow tvD (.arrow tvC .bool))))
    (.read () "u" (some tvD))) (.read () "v" (some tvC)))).fst

---------------------------------------------------------------------
-- Tests for evalIfValue attribute (Issue #812)
-- When a function has `evalIfValue 0`, its concreteEval should fire
-- when argument 0 is a value, even if other arguments are symbolic.

private def evalIfValueFuncs : Array (LFunc TestParams) :=
  #[-- concreteEval negates the first int arg and returns (-x) == y.
    -- With evalIfValue 0, this fires even when arg 1 is symbolic.
    { name := "NegEq",
      inputs := [("x", mty[int]), ("y", mty[int])],
      output := mty[bool],
      attr := #[.evalIfValue 0],
      concreteEval := some (fun _m _ args => match args with
        | [e1, e2] =>
          match LExpr.denoteInt e1 with
          | some x => .some (.eq () (.intConst () (- x)) e2)
          | none => .none
        | _ => .none) },
    -- Same function but without evalIfValue — concreteEval should NOT fire
    -- when the second argument is symbolic.
    { name := "NegEqNoAttr",
      inputs := [("x", mty[int]), ("y", mty[int])],
      output := mty[bool],
      concreteEval := some (fun _m _ args => match args with
        | [e1, e2] =>
          match LExpr.denoteInt e1 with
          | some x => .some (.eq () (.intConst () (- x)) e2)
          | none => .none
        | _ => .none) }]

private def evalIfValueFactory : @Factory TestParams := .ofArray evalIfValueFuncs

private def evalIfValueState : LState TestParams :=
  { (LState.init : LState TestParams) with
    config := { (LState.init : LState TestParams).config with
      factory := evalIfValueFactory } }

private theorem each_evalIfValueFunc_wf :
    ∀ lf, lf ∈ evalIfValueFuncs → LFuncWF lf := by
  intro lf hmem; simp only [evalIfValueFuncs, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl <;> exact {
    arg_nodup := by decide, body_or_concreteEval := by decide
    typeArgs_nodup := by decide, inputs_typevars_in_typeArgs := by decide
    output_typevars_in_typeArgs := by decide
    body_freevars := by decide, precond_freevars := by decide
    concreteEval_eraseMetadata := concreteEval_eraseMetadata_of_unit
    concreteEval_argmatch := by prove_ceval_argmatch
    concreteEval_freeVars := by prove_ceval_freeVars }

private theorem evalIfValueState_wf :
    FactoryWF evalIfValueState.config.factory := by
  constructor; intro lf hmem
  exact each_evalIfValueFunc_wf lf (FactoryG.ofArray_mem hmem)

-- Test: evalIfValue fires concreteEval when arg 0 is a value but arg 1 is symbolic.
-- NegEq(#5, x) should reduce to (#-5 == x) — arg 0 is negated, arg 1 passes through.
def test_evalIfValue := TestCase.new
  evalIfValueState
  esM[((~NegEq #5) x)]
  esM[(#-5 == x)]

/-- info: true -/
#guard_msgs in
#eval check test_evalIfValue

example : steps_well test_evalIfValue := by
  prove_steps_well test_evalIfValue evalIfValueState_wf

-- Test: without evalIfValue, concreteEval does NOT fire when arg 1 is symbolic.
-- NegEqNoAttr(#5, x) stays as NegEqNoAttr(#5, x)
def test_no_evalIfValue := TestCase.new
  evalIfValueState
  esM[((~NegEqNoAttr #5) x)]
  esM[((~NegEqNoAttr #5) x)]

/-- info: true -/
#guard_msgs in
#eval check test_no_evalIfValue

-- Test: evalIfValue with all args are values also works.
-- NegEq(#5, #10) reduces to (#-5 == #10), which further simplifies to #false.
def test_evalIfValue_all_values := TestCase.new
  evalIfValueState
  esM[((~NegEq #5) #10)]
  esM[#false]

/-- info: true -/
#guard_msgs in
#eval check test_evalIfValue_all_values

example : steps_well test_evalIfValue_all_values := by
  prove_steps_well test_evalIfValue_all_values evalIfValueState_wf

/-! ### Tests: `.value true` is actually produced by `LExpr.eval`

`LExpr.eval` returns `(v, .value true)` iff the entire recursive evaluation was
fully reduced — every intermediate recursive `eval` call itself returned
`.value true`.  These tests demonstrate that this "fully-reduced" tag is
actually reachable on a range of expressions, so downstream properties phrased
in terms of `.value true` are not vacuously true. -/

-- Helper: extract the `.snd` (result classification) after a full evaluation.
def checkResultValueTrue (t : TestCase) : Bool :=
  match (Lambda.LExpr.evalWithLState t.n t.σ t.e).snd with
  | .value true => true
  | _ => false

-- Test: a plain integer literal is a value, so `eval` returns `.value true`
-- at any fuel.
def test_vt_int_literal := TestCase.new ∅ esM[#42] esM[#42]

/-- info: true -/
#guard_msgs in
#eval check test_vt_int_literal
/-- info: true -/
#guard_msgs in
#eval checkResultValueTrue test_vt_int_literal

-- Test: a boolean literal is a value, so `eval` returns `.value true`.
def test_vt_bool_literal := TestCase.new ∅ esM[#true] esM[#true]

/-- info: true -/
#guard_msgs in
#eval check test_vt_bool_literal
/-- info: true -/
#guard_msgs in
#eval checkResultValueTrue test_vt_bool_literal

-- Test: `if true then #10 else #20` — the guard is a value `.value true`,
-- and the taken branch `#10` is also `.value true`.  So the ite reduces to
-- `#10` with `.value true`.
def test_vt_ite_true := TestCase.new ∅ esM[if #true then #10 else #20] esM[#10]

/-- info: true -/
#guard_msgs in
#eval check test_vt_ite_true
/-- info: true -/
#guard_msgs in
#eval checkResultValueTrue test_vt_ite_true

-- Test: `if false then #10 else #20` — the false branch fires.
def test_vt_ite_false := TestCase.new ∅ esM[if #false then #10 else #20] esM[#20]

/-- info: true -/
#guard_msgs in
#eval check test_vt_ite_false
/-- info: true -/
#guard_msgs in
#eval checkResultValueTrue test_vt_ite_false

-- Test: `Int.Add #20 #30` — the concreteEval fires with both args are values
-- `.value true`, so the outer result is `.value true` with `#50`.
def test_vt_int_add := TestCase.new
  testState
  esM[((~Int.Add #20) #30)]
  esM[#50]

/-- info: true -/
#guard_msgs in
#eval check test_vt_int_add
/-- info: true -/
#guard_msgs in
#eval checkResultValueTrue test_vt_int_add

-- Test: a nested `Int.Add ((Int.Add #1 #2) #3)` — each inner eval must return
-- `.value true`, and so must the outer.
def test_vt_int_add_nested := TestCase.new
  testState
  esM[((~Int.Add ((~Int.Add #1) #2)) #3)]
  esM[#6]

/-- info: true -/
#guard_msgs in
#eval check test_vt_int_add_nested
/-- info: true -/
#guard_msgs in
#eval checkResultValueTrue test_vt_int_add_nested

-- Test: β-reduction of a closed lambda applied to a value argument.
-- `(λ x. #17) #24` reduces to `#17` with `.value true`.
def test_vt_beta_const := TestCase.new
  ∅
  esM[((λ #17) #24)]
  esM[#17]

/-- info: true -/
#guard_msgs in
#eval check test_vt_beta_const
/-- info: true -/
#guard_msgs in
#eval checkResultValueTrue test_vt_beta_const

-- Test: β-reduction with an `Int.Add` in the body.
-- `((λ x. (Int.Add x #10)) #5)` reduces to `#15` with `.value true`.
def test_vt_beta_add := TestCase.new
  testState
  esM[((λ ((~Int.Add %0) #10)) #5)]
  esM[#15]

/-- info: true -/
#guard_msgs in
#eval check test_vt_beta_add
/-- info: true -/
#guard_msgs in
#eval checkResultValueTrue test_vt_beta_add

-- Test: three-argument concreteEval `Int.Add3 #1 #2 #3` returns `#6` with
-- `.value true`.
def test_vt_int_add3 := TestCase.new
  testState
  esM[(((~Int.Add3 #1) #2) #3)]
  esM[#6]

/-- info: true -/
#guard_msgs in
#eval check test_vt_int_add3
/-- info: true -/
#guard_msgs in
#eval checkResultValueTrue test_vt_int_add3

-- Test: an equality between two identical constants reduces to `#true` with
-- `.value true`.
def test_vt_eq_refl := TestCase.new ∅ esM[(#5 == #5)] esM[#true]

/-- info: true -/
#guard_msgs in
#eval check test_vt_eq_refl
/-- info: true -/
#guard_msgs in
#eval checkResultValueTrue test_vt_eq_refl

-- Test: an equality between two distinct constants reduces to `#false` with
-- `.value true`.
def test_vt_eq_neq := TestCase.new ∅ esM[(#5 == #6)] esM[#false]

/-- info: true -/
#guard_msgs in
#eval check test_vt_eq_neq
/-- info: true -/
#guard_msgs in
#eval checkResultValueTrue test_vt_eq_neq

-- Test: `IntAddAlias` is inlined and both arguments are values, so the
-- outer result is `.value true` at `#50`.
def test_vt_inline_alias := TestCase.new
  testState
  esM[((~IntAddAlias #20) #30)]
  esM[#50]

/-- info: true -/
#guard_msgs in
#eval check test_vt_inline_alias
/-- info: true -/
#guard_msgs in
#eval checkResultValueTrue test_vt_inline_alias

-- A factory with a datatype constructor (`Box`: no body, no `concreteEval`,
-- `isConstr`) plus `Int.Add`, for the constructor-certification tests below.
private def constrState : LState TestParams :=
  { (LState.init : LState TestParams) with
    config := { (LState.init : LState TestParams).config with
      factory := .ofArray ((testFuncs.push
        (LFuncG.mk (name := "Box") (isConstr := true)
          (inputs := [("x", mty[int])]) (output := mty[int]))).push
        (LFuncG.mk (name := "Pair") (isConstr := true)
          (inputs := [("x", mty[int]), ("y", mty[int])]) (output := mty[int]))) } }

-- Test: a constructor applied to an argument that is already a value is a value,
-- so `eval` certifies it `.value true`.
def test_vt_constr_value_arg := TestCase.new
  constrState
  esM[(~Box #5)]
  esM[(~Box #5)]

/-- info: true -/
#guard_msgs in
#eval check test_vt_constr_value_arg
/-- info: true -/
#guard_msgs in
#eval checkResultValueTrue test_vt_constr_value_arg

-- Test: a constructor applied to a REDUCIBLE argument: `Box (Int.Add #1 #1)`
-- rebuilds to `Box #2`, which is certified `.value true`.
def test_vt_constr_reducible_arg := TestCase.new
  constrState
  esM[(~Box ((~Int.Add #1) #1))]
  esM[(~Box #2)]

/-- info: true -/
#guard_msgs in
#eval check test_vt_constr_reducible_arg
/-- info: true -/
#guard_msgs in
#eval checkResultValueTrue test_vt_constr_reducible_arg

-- Test: a BINARY constructor with mixed-readiness arguments — the first needs
-- reduction, the second is already a value: `Pair (Int.Add #1 #1) #5`
-- rebuilds to `Pair #2 #5`, which is certified `.value true`,
-- exercising `argsAllFull` over a list where the argument statuses differ.
def test_vt_constr_mixed_args := TestCase.new
  constrState
  esM[((~Pair ((~Int.Add #1) #1)) #5)]
  esM[((~Pair #2) #5)]

/-- info: true -/
#guard_msgs in
#eval check test_vt_constr_mixed_args
/-- info: true -/
#guard_msgs in
#eval checkResultValueTrue test_vt_constr_mixed_args

-- Test: NESTED constructors — the inner `Box (Int.Add #1 #1)` must first
-- reduce to `Box #2`, a certified value, and the outer `Box` must then
-- recognize that certified argument as a value and itself be certified.
-- Exercises the new canonicity check through recursive evaluation.
def test_vt_constr_nested := TestCase.new
  constrState
  esM[(~Box (~Box ((~Int.Add #1) #1)))]
  esM[(~Box (~Box #2))]

/-- info: true -/
#guard_msgs in
#eval check test_vt_constr_nested
/-- info: true -/
#guard_msgs in
#eval checkResultValueTrue test_vt_constr_nested

/-! ### Contrastive tests: `eval` does NOT produce `.value true` on unreduced
expressions.  These show that `.value true` isn't trivially always returned. -/

-- Test: a bare free variable with no store binding stays `.nonvalue` (not
-- `.value true`), demonstrating the flag really distinguishes reduced vs not.
def test_nvt_stuck_fvar := TestCase.new ∅ esM[x] esM[x]

/-- info: true -/
#guard_msgs in
#eval check test_nvt_stuck_fvar
/-- info: false -/
#guard_msgs in
#eval checkResultValueTrue test_nvt_stuck_fvar

-- Test: `Int.Add #20 x` — one arg symbolic, so the outer stays `.nonvalue`,
-- not `.value true`.
def test_nvt_int_add_symbolic := TestCase.new
  testState
  esM[((~Int.Add #20) x)]
  esM[((~Int.Add #20) x)]

/-- info: true -/
#guard_msgs in
#eval check test_nvt_int_add_symbolic
/-- info: false -/
#guard_msgs in
#eval checkResultValueTrue test_nvt_int_add_symbolic

---------------------------------------------------------------------
-- Tests for `LExpr.run` on a fully applied uninterpreted function: the call is
-- a stuck redex on a Boolean constant, and not on a closed quantifier, which is
-- not a value.

-- f(x : bool) : bool, with neither a body nor a concreteEval.
private def uninterpFuncs : Array (LFunc TestParams) :=
  #[{ name := "f",
      inputs := [("x", mty[bool])],
      output := mty[bool] }]

private def uninterpState : LState TestParams :=
  { (LState.init : LState TestParams) with
    config := { (LState.init : LState TestParams).config with
      factory := .ofArray uninterpFuncs } }

/-- The result of `LExpr.run` on `e` in `uninterpState`: `ok` when it succeeds, and
    its error message otherwise. -/
private def runUninterp (e : LExprM TestParams) : String :=
  match LExpr.run uninterpState e with
  | .ok _ => "ok"
  | .error msg => s!"error: {msg}"

/-- info: "error: expression contains stuck redex" -/
#guard_msgs in
#eval runUninterp esM[((~f : bool → bool) #true)]

/-- info: "ok" -/
#guard_msgs in
#eval runUninterp esM[((~f : bool → bool) (∀ (bool): (%0 == %0)))]

---------------------------------------------------------------------
-- Tests that a closed quantifier is not propagated as a value: `eval` does not
-- apply a `concreteEval` to it, and a short-circuit connective does not decide
-- on it as its first operand.

-- g(x : bool) : bool, whose `concreteEval` returns `true` on any argument.
private def constTrueFuncs : Array (LFunc TestParams) :=
  #[{ name := "g",
      inputs := [("x", mty[bool])],
      output := mty[bool],
      concreteEval := some (fun _ _ _ => some (.boolConst () true)) }]

private def constTrueState : LState TestParams :=
  { (LState.init : LState TestParams) with
    config := { (LState.init : LState TestParams).config with
      factory := .ofArray constTrueFuncs } }

/-- `g` folds on a Boolean constant. -/
def test_ceval_const := TestCase.new constTrueState
  esM[((~g : bool → bool) #false)]
  esM[#true]

/-- info: true -/
#guard_msgs in
#eval check test_ceval_const

/-- `g` does not fold on a closed quantifier. -/
def test_ceval_quant := TestCase.new constTrueState
  esM[((~g : bool → bool) (∀ (bool): (%0 == %0)))]
  esM[((~g : bool → bool) (∀ (bool): (%0 == %0)))]

/-- info: true -/
#guard_msgs in
#eval check test_ceval_quant

private def boolOpsState : LState TestParams :=
  { (LState.init : LState TestParams) with
    config := { (LState.init : LState TestParams).config with
      factory := .ofArray #[(@boolAndFunc TestParams).func, (@boolOrFunc TestParams).func,
        (@boolImpliesFunc TestParams).func] } }

/-- `false && y`, `true || y` and `false → y` fold on a constant first operand. -/
def test_shortCircuit_const := [
  TestCase.new boolOpsState esM[((~Bool.And #false) #true)] esM[#false],
  TestCase.new boolOpsState esM[((~Bool.Or #true) #false)] esM[#true],
  TestCase.new boolOpsState esM[((~Bool.Implies #false) #false)] esM[#true]]

/-- info: [true, true, true] -/
#guard_msgs in
#eval test_shortCircuit_const.map check

/-- None of them folds on a closed quantifier as the first operand. -/
def test_shortCircuit_quant := [
  TestCase.new boolOpsState esM[((~Bool.And (∀ (bool): (%0 == %0))) #false)]
    esM[((~Bool.And (∀ (bool): (%0 == %0))) #false)],
  TestCase.new boolOpsState esM[((~Bool.Or (∀ (bool): (%0 == %0))) #true)]
    esM[((~Bool.Or (∀ (bool): (%0 == %0))) #true)],
  TestCase.new boolOpsState esM[((~Bool.Implies (∀ (bool): (%0 == %0))) #true)]
    esM[((~Bool.Implies (∀ (bool): (%0 == %0))) #true)]]

/-- info: [true, true, true] -/
#guard_msgs in
#eval test_shortCircuit_quant.map check

end EvalTest
---------------------------------------------------------------------
end LExpr
end Lambda
end
