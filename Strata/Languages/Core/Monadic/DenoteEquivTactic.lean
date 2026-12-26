/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Monadic.DenoteEquiv
public import Strata.Languages.Core.Monadic.LeanVCGen.Closers
public import Strata.DL.Semantics.Monadic.IterProps
public import Strata.DL.Imperative.Monadic.RuntimeProps
public import Strata.Languages.Core.Monadic.LeanVCGen.QuoteTerm
public meta import Lean.Meta.Tactic.Simp
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.ElabTerm
meta import Strata.Languages.Core.CallGraph

/-! # Rewriting Core denotations

`denote_simp h [ls]` rewrites a goal about the compositional denotation of a quoted Core program
to the computation it denotes: it unfolds the procedure lookup, the compositional semantics of
statements, commands, blocks, CFGs and calls, reads Core's operators through the evaluation
equations of `EvalLemmas` under the operator-resolution hypothesis `h : CoreOpsResolve F`, and
normalizes with the monad laws and the store equations of the simp set `lean_wp`. Stores built by
updates are kept folded, in a normal form where the updates are sorted by variable and each
variable is updated once (`RStore.update_comm`, `RStore.update_update`), and projections are
pushed through the updates (`RStore.project_update_comm`); comparisons of integers are written
with `<` and `≤`. The lemmas `ls` are added; they are typically the store equations of the entry
environment, and the closed forms of loops, stated through `intOf`. Calls are unfolded a bounded
number of levels deep, so a recursive callee needs a lemma about its meaning, which `denote_intro`
and `denote_equiv` accept with `allow_recursive`.

`denote_auto h [ls]` goes on to split on the conditions `denote_simp` leaves undecided and closes
each case with `omega` or `denote_finish`. `denote_intro` introduces the entry environment of a
`DenoteEquivOn` goal over `IntEnv xs` or `IntEnvL xs ls`, after proving that both procedures
exist, naming the integer the variable `x` holds `x` and its store equation `hx`, and the
operator-resolution hypothesis `hops`. `denote_equiv [ls]` is `denote_intro` followed by
`denote_auto` with these hypotheses and `ls`.

A structured loop is left folded (`cstmt` of the loop statement): its unfolding is an `iter` whose
body `simp` would rewrite under a binder, at an unknown environment. A loop is read instead by a
lemma about its statement, typically its closed form proved with `iter_eq_of_unfold` or
`iter_eq_iter_of_lockstep`. The unfolding of the `iter` of a CFG is not in the set either, since
`simp` would unfold the `iter` of a continuation without end: `denote_cfg` unfolds a CFG one
rewrite at a time, and fails on a run that diverges or goes around a loop more than
`denote.maxBlockVisits` (16) times (`cfgRun`).

Key definitions: `denote_simp`, `denote_cfg`, `denote_finish`, `denote_auto`, `denote_intro`,
`denote_equiv`, `intOf`, `REnv.withInt`, `IntEnv`, `IntEnvL`.
Key theorems: `cstmt_loop_eq_pure_of_det`.
-/

namespace Core.Monadic

open Imperative Imperative.Monadic Strata.Semantics.Monadic

public section

/-- The integer the variable `x` holds in `ρ`; `0` when it holds none. Closed forms of loops are
    stated through `intOf`, which determines the integers they start from: `denote_simp` then
    applies them as conditional rewrites. -/
@[expose] noncomputable def intOf (x : Expression.Ident)
    (ρ : Imperative.Monadic.REnv Expression Ref) : Int :=
  match ρ.store x with
  | some v => (LeanVCGen.asInt ρ.factory v).getD 0
  | none => 0

/-- When `x` holds the encoding of the integer `j` in `ρ`'s factory, `intOf x ρ` is `j`. -/
theorem intOf_eq {x : Expression.Ident} {ρ : Imperative.Monadic.REnv Expression Ref} {j : Int}
    (h : ρ.store x = some (Lambda.SemValue.ofInt ρ.factory.model.tcInterp j)) : intOf x ρ = j := by
  simp only [intOf, h, LeanVCGen.asInt_ofInt, Option.getD_some]

/-- `ρ` with the variable `x` set to the integer `a` of `ρ`'s factory. The states of a loop over
    integer variables are written `(ρ.withInt x a).withInt y b`, as the encoding of `(a, b)`. -/
@[expose] noncomputable def _root_.Imperative.Monadic.REnv.withInt
    (ρ : Imperative.Monadic.REnv Expression Ref) (x : Expression.Ident) (a : Int) :
    Imperative.Monadic.REnv Expression Ref :=
  { ρ with store := ρ.store.update x (Lambda.SemValue.ofInt ρ.factory.model.tcInterp a) }

/-- **Closed form of a deterministic loop**: `iter_eq_pure_of_det_enc` for the loop statement
    `.loop g m inv body md`, from a start `(ρ, pend)` that is the encoding `enc a` of an `a`
    satisfying `I`. Typically `a` is the tuple of the integers the loop's variables hold, and `enc`
    writes them into the entry environment with `withInt`; `hf` is then one `denote_simp`. -/
theorem cstmt_loop_eq_pure_of_det {α : Type} (π : String → Option Core.Procedure)
    (mode : Imperative.Monadic.CallMode) (chk : Event Expression → Bool) (D : CallMeaning Ref)
    (top : Bool) (scope : String) {g : Imperative.ExprOrNondet Expression}
    {m : Option Expression.Expr} {inv : List (String × Expression.Expr)}
    {body : List (Imperative.Stmt Expression (Imperative.CmdExt Expression))}
    {md : Imperative.MetaData Expression}
    (enc : α → Imperative.Monadic.REnv Expression Ref × List (Event Expression))
    (I : α → Prop) (μ : α → Nat) (cond : α → Prop) [DecidablePred cond] (next : α → α)
    (done final : α → Outcome Expression Ref × List (Event Expression))
    (hf : ∀ a, I a → loopStep Ref (.stmt scope (.loop g m inv body md)) g
        (fun ρ' p' => cstmts Ref π mode chk D top scope body ρ' p') (enc a) =
      if cond a then pure (.inl (enc (next a))) else pure (.inr (done a)))
    (hnext : ∀ a, I a → cond a → I (next a) ∧ μ (next a) < μ a)
    (hfin : ∀ a, I a → cond a → final (next a) = final a)
    (hdone : ∀ a, I a → ¬ cond a → done a = final a)
    (a : α) (ha : I a) (ρ : Imperative.Monadic.REnv Expression Ref) (pend : List (Event Expression))
    (he : (ρ, pend) = enc a) :
    cstmt Ref π mode chk D top scope (.loop g m inv body md) ρ pend = pure (final a) := by
  simp only [cstmt.eq_4 (P := Expression), he]
  exact iter_eq_pure_of_det_enc enc I μ cond next done final hf hnext hfin hdone a ha

/-- The variable `x` of `ρ` holds an integer of `ρ`'s factory. -/
@[expose] def HoldsInt (ρ : Imperative.Env Expression) (x : String) : Prop :=
  ∃ a, ρ.store ⟨x, ()⟩ = some (Lambda.SemValue.ofInt ρ.factory.model.tcInterp a)

/-- The factory of `ρ` resolves Core's operators, and the variables `xs` hold integers. -/
@[expose] def IntEnv (xs : List String) (ρ : Imperative.Env Expression) : Prop :=
  LeanVCGen.CoreOpsResolve ρ.factory.factory ∧ ∀ x ∈ xs, HoldsInt ρ x

/-- `IntEnv xs ρ`, and the local variables `ls` are not yet defined. -/
@[expose] def IntEnvL (xs ls : List String) (ρ : Imperative.Env Expression) : Prop :=
  IntEnv xs ρ ∧ ∀ l ∈ ls, ρ.store ⟨l, ()⟩ = none

/-- `IntEnv` holds of any sublist of its variables. -/
theorem IntEnv.mono {xs xs' : List String} (hx : ∀ x ∈ xs', x ∈ xs)
    {ρ : Imperative.Env Expression} (h : IntEnv xs ρ) : IntEnv xs' ρ :=
  ⟨h.1, fun x hm => h.2 x (hx x hm)⟩

/-- `IntEnvL` holds of any sublists of its variables and of its locals. -/
theorem IntEnvL.mono {xs xs' ls ls' : List String} (hx : ∀ x ∈ xs', x ∈ xs)
    (hl : ∀ l ∈ ls', l ∈ ls) {ρ : Imperative.Env Expression} (h : IntEnvL xs ls ρ) :
    IntEnvL xs' ls' ρ :=
  ⟨h.1.mono hx, fun l hm => h.2 l (hl l hm)⟩

open Lean Meta in
/-- The weak head normal form of `e` at default transparency, and, along a list's spine, of each
    tail and element; `none` unless the result is a constructor application. -/
meta partial def whnfSpine? (e : Expr) : MetaM (Option Expr) := do
  let r ← withTransparency .default (Meta.whnf e)
  unless r.getAppFn.isConst do return none
  let some (.ctorInfo _) := (← getEnv).find? r.getAppFn.constName! | return none
  if r.isAppOfArity ``List.cons 3 then
    let some t ← whnfSpine? (r.getArg! 2) | return none
    let h ← withTransparency .default (Meta.whnf (r.getArg! 1))
    return some (mkApp3 r.getAppFn (r.getArg! 0) h t)
  return some r

open Lean Meta in
/-- The literal a closed term reduces to by `whnfSpine?`; `none` for a term with free variables
    or metavariables, or one that does not reduce to a literal. -/
meta def reduceClosedLit? (e : Expr) : MetaM (Option Expr) := do
  if e.hasFVar || e.hasMVar then return none
  let some r ← whnfSpine? e | return none
  if r == e then return none
  return some r

open Lean Meta in
/-- Evaluates a closed procedure lookup, `Program.findProcByString? p n` or the instantiated callee
    `Calls.typeInstantiatedCallee π n tyArgs`, to the literal it reduces to. The lemmas of the
    lookup do not apply under `simp`: a quoted program writes a header's parameters as a list
    literal where the header's field has the type `LMonoTySignature`, and the two agree only after
    unfolding the semireducible `ListMap`. The other simprocs of this section evaluate, for the
    same reason, the closed parameter and argument lists of a call. -/
simproc ↓ reduceProcLookup (Imperative.Calls.typeInstantiatedCallee _ _ _) := fun e => do
  let some r ← reduceClosedLit? e | return .continue
  return .done { expr := r }

open Lean Meta in
/-- `reduceProcLookup` for `Program.findProcByString?`. -/
simproc ↓ reduceFindProc (Core.Program.findProcByString? _ _) := fun e => do
  let some r ← reduceClosedLit? e | return .continue
  return .done { expr := r }

open Lean Meta in
/-- `reduceProcLookup` for the keys of a closed `ListMap`. -/
simproc ↓ reduceListMapKeys (ListMap.keys _) := fun e => do
  let some r ← reduceClosedLit? e | return .continue
  return .done { expr := r }

open Lean Meta in
/-- `reduceProcLookup` for a closed `List.filter`. -/
simproc ↓ reduceListFilter (List.filter _ _) := fun e => do
  let some r ← reduceClosedLit? e | return .continue
  return .done { expr := r }

open Lean Meta in
/-- `reduceProcLookup` for a closed `List.filterMap`. -/
simproc ↓ reduceListFilterMap (List.filterMap _ _) := fun e => do
  let some r ← reduceClosedLit? e | return .continue
  return .done { expr := r }

open Lean Meta in
/-- `reduceProcLookup` for the input expressions of a closed argument list. -/
simproc ↓ reduceInputExprs (Imperative.Calls.getInputExprs _) := fun e => do
  let some r ← reduceClosedLit? e | return .continue
  return .done { expr := r }

open Lean Meta in
/-- `reduceProcLookup` for the output arguments of a closed argument list. -/
simproc ↓ reduceOutArgs (Imperative.CallArg.getOutArgs _) := fun e => do
  let some r ← reduceClosedLit? e | return .continue
  return .done { expr := r }

open Lean Meta in
/-- `reduceProcLookup` for the assigned variables of a closed argument list. -/
simproc ↓ reduceLhs (Imperative.CallArg.getLhs _) := fun e => do
  let some r ← reduceClosedLit? e | return .continue
  return .done { expr := r }

open Lean Meta in
/-- `reduceProcLookup` for the output-only parameters of a closed header. -/
simproc ↓ reduceOutputOnly (Imperative.Calls.outputOnlyParams _) := fun e => do
  let some r ← reduceClosedLit? e | return .continue
  return .done { expr := r }

open Lean Meta in
/-- `reduceProcLookup` for the in-out parameters of a closed header. -/
simproc ↓ reduceInout (Imperative.Calls.inoutParams _) := fun e => do
  let some r ← reduceClosedLit? e | return .continue
  return .done { expr := r }

open Lean Meta in
/-- `reduceProcLookup` for the input parameters of a closed header. -/
simproc ↓ reduceInputParams (Imperative.ProcedureHeader.inputParams _) := fun e => do
  let some r ← reduceClosedLit? e | return .continue
  return .done { expr := r }

open Lean Meta in
/-- `reduceProcLookup` for the output parameters of a closed header. -/
simproc ↓ reduceOutputParams (Imperative.ProcedureHeader.outputParams _) := fun e => do
  let some r ← reduceClosedLit? e | return .continue
  return .done { expr := r }

end -- public section

open Lean in
/-- The applications of `c` to `n` arguments among the subterms of `e`, each shared subterm
    visited once; the partial applications along their spines are left out. -/
meta partial def collectAppsOfArity (c : Name) (n : Nat) (e : Expr) : MetaM (Array Expr) := do
  let rec go (e : Expr) : StateM (Std.HashSet Expr × Array Expr) Unit := do
    if (← get).1.contains e then return
    modify fun (v, acc) => (v.insert e, if e.isAppOfArity c n then acc.push e else acc)
    match e with
    | .app f a => go f; go a
    | .mdata _ b => go b
    | _ => pure ()
  return ((go e).run (∅, #[])).2.2

/-- One pass of `denote_simp`, which unfolds no call, and succeeds without change when nothing
    simplifies. -/
syntax "denote_simp_pass " term:max " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| denote_simp_pass $h [$ls,*]) => `(tactic|
    simp (maxSteps := 10000000) (failIfUnchanged := false) only [
    Core.Monadic.procDenote,
    Core.Monadic.reduceFindProc, Core.Monadic.reduceProcLookup, Core.Monadic.reduceListMapKeys,
    Core.Monadic.reduceListFilter, Core.Monadic.reduceListFilterMap, Core.Monadic.reduceInputExprs,
    Core.Monadic.reduceOutArgs,
    Core.Monadic.reduceLhs, Core.Monadic.reduceOutputOnly, Core.Monadic.reduceInout,
    Core.Monadic.reduceInputParams, Core.Monadic.reduceOutputParams, Core.Monadic.readOuts,
    Imperative.Monadic.cdenote, Imperative.Monadic.MAnyConfig.ofConfig,
    Imperative.Monadic.MConfig.ofConfig, Imperative.Monadic.MCFGConfig.ofConfig,
    Imperative.Body.startConfig, Imperative.Monadic.cconf, Imperative.Monadic.ccfgConf,
    Imperative.Monadic.cstmt.eq_1, Imperative.Monadic.cstmt.eq_2, Imperative.Monadic.cstmt.eq_3,
    Imperative.Monadic.cstmt.eq_5, Imperative.Monadic.cstmts, Imperative.Monadic.ccmds,
    Imperative.Monadic.ctransfer, Imperative.Monadic.cblock, Imperative.Monadic.cbody,
    Imperative.Monadic.cmdMean, Imperative.Monadic.cmdStep, Imperative.Monadic.baseStep,
    Imperative.Monadic.emit, Imperative.Monadic.guardVal, Imperative.Monadic.evalBool,
    Imperative.Monadic.require, Strata.Semantics.Monadic.M.ofOption,
    Imperative.Monadic.RStore.update, Imperative.Monadic.RStore.project,
    Imperative.Monadic.Outcome.andThen, Imperative.Monadic.commit,
    Imperative.Monadic.callStep, Imperative.Monadic.callEntry,
    Imperative.Monadic.callExit, Imperative.Monadic.evalExprs, Imperative.Monadic.readValues,
    Imperative.Monadic.initStates, Imperative.Monadic.updateStates, Imperative.Monadic.storedTys,
    Imperative.Monadic.preEvents, Imperative.Monadic.postEvents, Imperative.Body.isOpaque,
    Core.Monadic.LeanVCGen.eval_intAdd_eq $h, Core.Monadic.LeanVCGen.eval_intSub_eq $h,
    Core.Monadic.LeanVCGen.eval_intMul_eq $h,
    Core.Monadic.LeanVCGen.eval_intDiv_eq $h, Core.Monadic.LeanVCGen.eval_intMod_eq $h,
    Core.Monadic.LeanVCGen.eval_intLt_eq $h,
    Core.Monadic.LeanVCGen.eval_intLe_eq $h, Core.Monadic.LeanVCGen.eval_intGt_eq $h,
    Core.Monadic.LeanVCGen.eval_intGe_eq $h,
    Core.Monadic.LeanVCGen.eval_boolAnd_eq $h, Core.Monadic.LeanVCGen.eval_boolOr_eq $h,
    Core.Monadic.LeanVCGen.eval_boolImplies_eq $h, Core.Monadic.LeanVCGen.eval_boolNot_eq $h,
    lean_wp,
    bind_pure_comp, map_pure, pure_bind, bind_assoc, Functor.map_map, beq_self_eq_true,
    ↓reduceIte, String.reduceEq, reduceCtorEq, Int.reduceAdd, Int.reduceSub, Int.reduceMul,
    Imperative.Monadic.RStore.update_update, Imperative.Monadic.RStore.update_comm,
    Imperative.Monadic.RStore.project_update_comm, Imperative.Monadic.RStore.update_project,
    Imperative.Monadic.RStore.project_self, Core.Monadic.intOf, Imperative.Monadic.REnv.withInt,
    Core.Monadic.LeanVCGen.asInt_ofInt,
    Option.getD_some, ge_iff_le, gt_iff_lt, Int.not_lt, Int.not_le, $ls,*])

open Lean Elab Tactic Meta in
/-- `denote_simp h [ls]` on the main goal, focused on it: a pass of `denote_simp_pass`, then, as
    long as the goal holds a call, an unfolding of the call and another pass, at most `32` levels
    deep. With `strict`, fails when the goal is left unchanged. -/
meta def denoteSimpCore (h : Term) (ls : Array (TSyntax ``Lean.Parser.Tactic.simpLemma))
    (strict : Bool) : TacticM Unit := focus do
  let t₀ ← instantiateMVars (← getMainTarget)
  let pass ← `(tactic| denote_simp_pass $h [$ls,*])
  evalTactic pass
  let mut depth := 0
  repeat
    let some g := (← getGoals).head? | break
    let before ← instantiateMVars (← g.getType)
    evalTactic (← `(tactic|
      simp (failIfUnchanged := false) only [Imperative.Monadic.callMeaning.eq_1]))
    let some g' := (← getGoals).head? | break
    if (← instantiateMVars (← g'.getType)) == before then break
    if depth == 32 then
      throwError "denote_simp: calls nested more than 32 deep, as through a recursive callee, \
        which needs a lemma about its meaning in the lemma list"
    depth := depth + 1
    evalTactic pass
  if strict then
    if let [g] ← getGoals then
      if (← instantiateMVars (← g.getType)) == t₀ then
        throwError "denote_simp: no progress"

/-- Rewrites the compositional denotation of a quoted Core program to the computation it denotes,
    reading Core's operators under `h : CoreOpsResolve F`, with the extra lemmas `ls`. Calls are
    unfolded one level at a time, at most `32` levels deep: beyond that, `denote_simp` fails, since
    the callee is likely recursive and needs a lemma about its meaning among `ls`, which
    `denote_simp` applies before it unfolds a call. Acts on the main goal only, and fails when it
    leaves it unchanged. -/
syntax "denote_simp " term:max (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `denote_simp`, which succeeds without change when nothing simplifies. -/
syntax "denote_simp_any " term:max (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| denote_simp $h $[[$ls,*]]?) =>
    denoteSimpCore h (ls.map (·.getElems) |>.getD #[]) true
  | `(tactic| denote_simp_any $h $[[$ls,*]]?) =>
    denoteSimpCore h (ls.map (·.getElems) |>.getD #[]) false

/-- The complement of a comparison of integers, written with `<` and `≤` as `denote_simp` writes
    it: `b ≤ a` for `a < b`, and `b < a` for `a ≤ b`. -/
meta def intComplement? (c : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  let isInt (t : Lean.Expr) := t.isConstOf ``Int
  if c.isAppOfArity ``LT.lt 4 && isInt (c.getArg! 0) then
    return some (← Lean.Meta.mkAppM ``LE.le #[c.getArg! 3, c.getArg! 2])
  if c.isAppOfArity ``LE.le 4 && isInt (c.getArg! 0) then
    return some (← Lean.Meta.mkAppM ``LT.lt #[c.getArg! 3, c.getArg! 2])
  return none

/-- Splits on the condition of the first `if` of the goal whose condition is closed under the
    goal's binders, and decides it in both cases, under binders too; a comparison of integers
    decides its complement as well (`intComplement?`), so that the two sides of an equivalence,
    which may test one condition as `a < b` and as `b ≤ a`, are split together. Unlike `split`,
    it never splits a `match`, whose cases would hide the computation `denote_simp` has to read.
    A case whose hypotheses are contradictory is closed by `omega`. -/
syntax "denote_split" : tactic

open Lean Elab Tactic Meta in
/-- The condition of the first `if` of the main goal whose condition is closed under the goal's
    binders. -/
meta def splitCond? : TacticM (Option Expr) := withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  return (tgt.find? fun e =>
    (e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5) && !(e.getArg! 1).hasLooseBVars).map
      (·.getArg! 1)

open Lean Elab Tactic Meta in
/-- Splits the main goal on the condition `c` (see `denote_split`). -/
meta def splitOn (c : Expr) : TacticM Unit := withMainContext do
  let cs ← Term.exprToSyntax c
  match ← intComplement? c with
  | some c' =>
    let cs' ← Term.exprToSyntax c'
    evalTactic (← `(tactic| by_cases hc : $cs <;> first
      | (have hc' : ¬ $cs' := by omega
         simp only [hc, hc', ↓reduceIte, ↓reduceDIte, decide_true, decide_false])
      | (have hc' : $cs' := by omega
         simp only [hc, hc', ↓reduceIte, ↓reduceDIte, decide_true, decide_false])))
  | none =>
    evalTactic (← `(tactic| by_cases hc : $cs <;>
      simp only [hc, ↓reduceIte, ↓reduceDIte, decide_true, decide_false]))
  evalTactic (← `(tactic| all_goals try (exfalso; omega)))

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| denote_split) => do
    let some c ← splitCond? | throwError "denote_split: no `if` to split on"
    splitOn c

/-- How often a path of a CFG run (`cfgRun`) may enter one block before it is taken to go around a
    loop whose bound is symbolic or large. -/
meta register_option denote.maxBlockVisits : Nat := {
  defValue := 16
  descr := "denote_cfg: how often a path of a CFG run may enter one block"
}

open Lean in
/-- The unfoldings that led to an `iter` of a CFG run, along every path to it: the `iter`s
    unfolded on the way, and how often each block of each CFG was entered. -/
structure Lineage where
  starts : Std.HashSet Expr := {}
  visits : Std.HashMap (Expr × String) Nat := {}

open Lean in
/-- The lineage of an `iter` reached along two paths: the union of the two. -/
meta def Lineage.merge (l l' : Lineage) : Lineage where
  starts := l'.starts.fold (·.insert ·) l.starts
  visits := l'.visits.fold (fun m k n => m.insert k (max n (m.getD k 0))) l.visits

open Lean in
/-- The label of the start `(label, ρ, pend)` of a CFG run, when it is a literal. -/
meta def cfgLabel? (a : Expr) : Option String :=
  if a.isAppOfArity ``Prod.mk 4 then
    match a.getArg! 2 with
    | .lit (.strVal l) => some l
    | _ => none
  else none

open Lean Meta in
/-- The `iter`s of the type of `g` closed under its binders. -/
meta def goalIters (g : MVarId) : MetaM (Array Expr) := do
  let tgt ← instantiateMVars (← g.getType)
  return (← collectAppsOfArity ``Strata.Semantics.Monadic.iter 7 tgt).filter (!·.hasLooseBVars)

/-- The lemmas with which `denote_cfg` reads the blocks of a CFG. -/
meta def cfgLemmas : Lean.MacroM (Array (Lean.TSyntax ``Lean.Parser.Tactic.simpLemma)) := do
  return #[← `(Lean.Parser.Tactic.simpLemma| Imperative.Monadic.ccfg),
    ← `(Lean.Parser.Tactic.simpLemma| List.lookup),
    ← `(Lean.Parser.Tactic.simpLemma| String.reduceBEq)]

open Lean Elab Tactic Meta in
/-- The hypotheses of the main goal that compare integers, or negate a comparison: the
    conditions `denote_split` has decided, which decide the same conditions in the runs of a CFG
    that `denote_cfg` reaches later. -/
meta def comparisonHyps : TacticM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :=
  withMainContext do
    let isCmp (t : Expr) : Bool :=
      (t.isAppOfArity ``LT.lt 4 || t.isAppOfArity ``LE.le 4) && (t.getArg! 0).isConstOf ``Int
    let mut acc := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars (← whnfR d.type)
      let t' := if t.isAppOfArity ``Not 1 then t.getArg! 0 else t
      if isCmp t' then
        acc := acc.push (← `(Lean.Parser.Tactic.simpLemma| $(← Term.exprToSyntax d.toExpr):term))
    return acc

open Lean in
/-- `e` with its `if`s on the condition `c` decided as `c` being `b`, and those on the complement
    `c'` of `c` decided the other way: the rewrite `denote_split` makes in a case. A dependent `if`
    is decided when its chosen branch does not use the proof of its condition; otherwise it is
    left, since the branch is then applied to a hypothesis the split has yet to introduce. -/
meta def decideIn (c : Expr) (c' : Option Expr) (b : Bool) (e : Expr) : Expr :=
  e.replace fun t =>
    let isIte := t.isAppOfArity ``ite 5
    if isIte || t.isAppOfArity ``dite 5 then
      let cond := t.getArg! 1
      let pick (v : Bool) : Option Expr :=
        let br := if v then t.getArg! 3 else t.getArg! 4
        if isIte then some br
        else match br with
          | .lam _ _ body _ => if body.hasLooseBVars then none else some body
          | _ => none
      if cond == c then pick b
      else if some cond == c' then pick !b
      else none
    else none

open Lean Elab Tactic Meta in
/-- `denote_cfg h [ls]` on the main goal, focused on it, given the lineages `lin` of the `iter`s
    already unfolded; returns the lineages extended with the `iter`s it reaches. After a
    `denote_simp`, it unfolds the first `iter` of the goal whose start is at a literal label, then
    `denote_simp` again, until no such `iter` is left. A run whose label a condition chooses is
    left to `denote_auto`'s split on the condition, which decides the label. The lineages make it
    end: it fails when an `iter` comes back on a path that has unfolded it, from the same start,
    since the run then diverges, and when a path enters one block of a CFG more than
    `denote.maxBlockVisits` (16) times, since the run then goes around a loop whose bound is
    symbolic or large. Both need a lemma about the loop. The comparisons among the hypotheses
    (`comparisonHyps`) are added to `ls`. -/
meta def cfgRun (h : Term) (ls : Array (TSyntax ``Lean.Parser.Tactic.simpLemma))
    (lin : Std.HashMap Expr Lineage) : TacticM (Std.HashMap Expr Lineage) := focus do
  let ls := (← liftMacroM cfgLemmas) ++ (← comparisonHyps) ++ ls
  denoteSimpCore h ls false
  let mut lin := lin
  repeat
    let some g := (← getGoals).head? | break
    let now ← goalIters g
    let some e := now.find? (fun e : Expr => (cfgLabel? (e.getArg! 6)).isSome) | break
    let l := lin.getD e {}
    let f := e.getArg! 5
    let a := e.getArg! 6
    let lab := (cfgLabel? a).getD ""
    let n := l.visits.getD (f, lab) 0 + 1
    let maxVisits := denote.maxBlockVisits.get (← getOptions)
    if n > maxVisits then
      throwError "denote_cfg: a path of the CFG run enters the block {lab} more than \
        {maxVisits} times: it goes around a loop whose bound is symbolic or large, which needs \
        a lemma about the loop in the lemma list, or a larger `denote.maxBlockVisits`"
    let l' : Lineage := { starts := l.starts.insert e, visits := l.visits.insert (f, lab) n }
    let (fs, as) ← g.withContext do
      pure (← Term.exprToSyntax f, ← Term.exprToSyntax a)
    let s ← saveState
    try evalTactic (← `(tactic| rw [Strata.Semantics.Monadic.iter.eq_1 $fs $as]))
    catch _ => s.restore; break
    denoteSimpCore h ls false
    let some g' := (← getGoals).head? | break
    for x in ← goalIters g' do
      unless now.contains x && x != e do
        if l'.starts.contains x then
          throwError "denote_cfg: the CFG run comes back to a block it has left, from the same \
            environment, so it diverges: its loop needs a lemma in the lemma list"
        lin := lin.insert x ((lin.getD x {}).merge l')
  return lin

/-- `denote_simp` followed by unfoldings of the first `iter` of the goal, each followed by
    `denote_simp`, until no `iter` is left (`cfgRun`): the run of a CFG, along the branches its
    conditions decide. An unfolding is a rewrite rather than a `simp` lemma, which would unfold the
    `iter` of a CFG's continuation without end. Fails on a run that diverges or goes around a loop
    more than `denote.maxBlockVisits` (16) times. -/
syntax "denote_cfg " term:max (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| denote_cfg $h $[[$ls,*]]?) =>
    discard <| cfgRun h (ls.map (·.getElems) |>.getD #[]) {}

/-- Closes the goals `denote_simp h` leaves after a case split: `denote_simp h [ls]` again, then
    `simp` with the lemmas `ls` and the pointwise readings of store updates and projections, which
    apply once an outcome's store is read at a variable; an equation of two returned observations
    left over is reduced to the equations of the integers they hold, for `omega`. Fails, at the
    goal it leaves, unless it closes the goal. -/
syntax "denote_finish " term:max (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| denote_finish $h) => `(tactic| denote_finish $h [])
  | `(tactic| denote_finish $h [$ls,*]) => `(tactic| (
    denote_simp_any $h [$ls,*]
    try simp [Imperative.Monadic.RStore.update, Imperative.Monadic.RStore.project, $ls,*]
    try (refine congrArg pure ?_
         (try simp only [Sum.inl.injEq, Sum.inr.injEq, Option.some.injEq, List.cons.injEq,
           Core.Monadic.LeanVCGen.ofInt_inj_ref, Core.Monadic.LeanVCGen.ofInt_inj, and_true]) <;>
         omega)
    done))

/-- `denote_cfg h [ls]`, then a case split (`denote_split`) on every condition left undecided,
    each followed, while the run of a CFG is left, by `denote_cfg h [ls]`, which goes on with the
    branches the condition decides; each case is closed by `omega` (a contradictory one) or
    `denote_finish h [ls]`, which reports the goal it cannot close. The lineages of the CFG runs
    are kept across the splits (`decideIn`), so that a loop unrolled one split at a time is still
    caught. -/
syntax "denote_auto " term:max (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| denote_auto $h $[[$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    let mut lin ← cfgRun h ls {}
    let mut todo ← getGoals
    let mut done : Array MVarId := #[]
    while true do
      let g :: rest := todo | break
      todo := rest
      if ← g.isAssigned then continue
      setGoals [g]
      let some c ← splitCond? | done := done.push g; continue
      -- The runs of a CFG whose start the split decides keep their lineage.
      let c' ← g.withContext (intComplement? c)
      for e in ← goalIters g do
        if let some l := lin.get? e then
          for b in [true, false] do
            let e' := decideIn c c' b e
            if e' != e then lin := lin.insert e' ((lin.getD e' {}).merge l)
      splitOn c
      let mut made := []
      for g' in ← getGoals do
        setGoals [g']
        let tgt ← instantiateMVars (← g'.getType)
        if (tgt.find? (·.isConstOf ``Strata.Semantics.Monadic.iter)).isSome then
          lin ← cfgRun h ls lin
        made := made ++ (← getGoals)
      todo := made ++ todo
    setGoals done.toList
    evalTactic (← `(tactic| all_goals first | omega | denote_finish $h [$ls,*]))

open Lean Elab Tactic Meta in
/-- The strings of a list literal of string literals. -/
meta def stringListLit (e : Expr) : MetaM (List String) := do
  let some (_, es) := (← instantiateMVars e).listLit?
    | throwError "denote_intro: {e} is not a list literal"
  es.mapM fun e => match e with
    | .lit (.strVal s) => pure s
    | _ => throwError "denote_intro: {e} is not a string literal"

open Lean Elab Tactic Meta in
/-- The local hypothesis of the main goal most recently named `n`. -/
meta def mainHyp (n : Name) : TacticM Expr := withMainContext do
  let some d := (← getLCtx).findFromUserName? n
    | throwError "denote_intro: no hypothesis {n}"
  return d.toExpr

open Lean in
/-- The full applications of the constructor `c` among the subterms of `e`, each shared subterm
    visited once; the partial applications along their spines are left out. -/
meta def collectApps (c : Name) (e : Expr) : MetaM (Array Expr) := do
  let .ctorInfo info ← getConstInfo c | throwError "collectApps: {c} is not a constructor"
  collectAppsOfArity c (info.numParams + info.numFields) e

open Lean in
/-- The first string literal among the subterms of `e`. -/
meta def firstStrLit? (e : Expr) : Option String :=
  match e.find? fun e => e matches .lit (.strVal _) with
  | some (.lit (.strVal s)) => some s
  | _ => none

open Lean Elab Tactic Meta in
/-- Fails when one of the procedures `qs` of the quoted program `p`, or a procedure they call
    transitively, is recursive: `denote_simp` would unfold its calls without end. The call graph is
    read off the term of `p`, reduced to a `Program.mk`, from its declarations `Decl.proc` and
    their calls `CmdExt.call`; the names `qs` are reduced to string literals. Fails too when the
    program or a name does not reduce so, since recursion then cannot be checked; `allow_recursive`
    skips the check. -/
meta def checkNotRecursive (p : Expr) (qs : List Expr) : TacticM Unit := do
  let p ← withTransparency .default <| whnf (← instantiateMVars p)
  unless p.isAppOf ``Core.Program.mk do
    throwError "denote_intro: the program does not reduce to a `Program.mk`, so the recursion of \
      its procedures cannot be checked; quote it with `quote_program%`, or pass `allow_recursive`"
  let mut items : List (String × List String) := []
  for d in ← collectApps ``Core.Decl.proc p do
    let some h := (← collectApps ``Core.Procedure.Header.mk d)[0]? | continue
    let some name := firstStrLit? (h.getArg! 0) | continue
    let calls := (← collectApps ``Imperative.CmdExt.call d).toList.filterMap fun c =>
      firstStrLit? (c.getArg! 1)
    items := (name, calls) :: items
  let cg := Core.buildCallGraph items
  for q in qs do
    let .lit (.strVal q) ← withTransparency .default <| whnf (← instantiateMVars q)
      | throwError "denote_intro: the procedure name {q} does not reduce to a string literal, so \
          its recursion cannot be checked; pass `allow_recursive`"
    unless items.any (·.1 == q) do
      throwError "denote_intro: the procedure {q} cannot be read off the program's term, so its \
        recursion cannot be checked; pass `allow_recursive`"
    for r in q :: cg.getCalleesClosure q do
      if cg.isRecursive r then
        throwError "denote_intro: the procedure {r}, which {q} reaches, is recursive; \
          `denote_simp` would unfold its calls without end. Give a lemma about its meaning \
          and pass `allow_recursive`"

open Lean Elab Tactic Meta in
/-- Introduces the entry environment of a goal `DenoteEquivOn p pre q₁ q₂ outs` whose precondition
    `pre` is `IntEnv xs` or `IntEnvL xs ls`, after proving that `q₁` and `q₂` exist and checking
    that they reach no recursive procedure (`checkNotRecursive`): the check
    reading `chk`, the environment `ρ₀`, the operator-resolution hypothesis `hops`, for each
    variable `x` of `xs` the integer `x` it holds and its store equation `hx`, and for each local
    `l` of `ls` the equation `hl` that it is undefined. Returns `hops` and the store equations, as
    hypotheses rather than names, which other names may shadow. With `strict`, fails when two of
    the names clash, since a name would then shadow another. With `allowRec`, recursion is not
    checked: a recursive callee is then read through a lemma about its meaning. -/
meta def denoteIntroCore (strict allowRec : Bool) : TacticM (Expr × Array Expr) := do
  let tgt ← instantiateMVars (← getMainTarget)
  unless tgt.isAppOfArity ``DenoteEquivOn 5 do
    throwError "denote_intro: the goal is not a `DenoteEquivOn`"
  let pre := tgt.getArg! 1
  let (xs, ls, hasL) ←
    if pre.isAppOfArity ``IntEnvL 2 then
      pure (← stringListLit (pre.getArg! 0), ← stringListLit (pre.getArg! 1), true)
    else if pre.isAppOfArity ``IntEnv 1 then
      pure (← stringListLit (pre.getArg! 0), [], false)
    else throwError "denote_intro: the precondition is not `IntEnv xs` or `IntEnvL xs ls`"
  if strict then
    let names := ["chk", "ρ₀", "hops"] ++ xs ++ (xs ++ ls).map ("h" ++ ·)
    if let some n := names.find? fun n => names.count n > 1 then
      throwError "denote_intro: the name {n} would be given to two hypotheses; rename the \
        variable, or use `denote_equiv`, which does not rely on the names"
  for q in [tgt.getArg! 2, tgt.getArg! 3] do
    let look ← withTransparency .default <| whnf
      (mkApp2 (mkConst ``Core.Program.findProcByString?) (tgt.getArg! 0) q)
    if look.isAppOf ``Option.none then
      throwError "denote_intro: the program has no procedure {q}"
    unless look.isAppOf ``Option.some do
      throwError "denote_intro: the lookup of the procedure {q} does not evaluate; the program \
        must be a quoted program (`quote_program%`)"
  unless allowRec do checkNotRecursive (tgt.getArg! 0) [tgt.getArg! 2, tgt.getArg! 3]
  evalTactic (← `(tactic| refine DenoteEquivOn.intro ?_ ?_ ?_))
  for _ in [0:2] do evalTactic (← `(tactic| rfl))
  let chk := mkIdent `chk
  let ρ₀ := mkIdent `ρ₀
  let hops := mkIdent `hops
  evalTactic (← `(tactic| intro $chk $ρ₀ hpre))
  if hasL then evalTactic (← `(tactic| obtain ⟨⟨$hops, hin⟩, hloc⟩ := hpre))
  else evalTactic (← `(tactic| obtain ⟨$hops, hin⟩ := hpre))
  let hopsE ← mainHyp `hops
  let mut hs := #[]
  for x in xs do
    let xi := mkIdent (.mkSimple x)
    let hx := mkIdent (.mkSimple ("h" ++ x))
    evalTactic (← `(tactic| obtain ⟨$xi, $hx⟩ := hin $(quote x) (by simp)))
    hs := hs.push (← mainHyp hx.getId)
  for l in ls do
    let hl := mkIdent (.mkSimple ("h" ++ l))
    evalTactic (← `(tactic| have $hl := hloc $(quote l) (by simp)))
    hs := hs.push (← mainHyp hl.getId)
  evalTactic (← `(tactic| clear hin))
  if hasL then evalTactic (← `(tactic| clear hloc))
  return (hopsE, hs)

/-- Introduces the entry environment of a goal `DenoteEquivOn p (IntEnv xs) …` or
    `DenoteEquivOn p (IntEnvL xs ls) …` (see `denoteIntroCore`). -/
syntax "denote_intro" (ppSpace &"allow_recursive")? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| denote_intro $[allow_recursive%$r]?) => discard (denoteIntroCore true r.isSome)

/-- `denote_intro`, then `denote_auto hops` with `hops`, the store equations it introduces and the
    lemmas `ls`: proves a `DenoteEquivOn` between loop-free procedures, or procedures whose loops
    have closed forms among `ls` (`hops` discharges their operator-resolution premise). It passes
    the hypotheses themselves, so names that shadow one another do no harm. With
    `allow_recursive`, a procedure may reach a recursive one, read through a lemma about its
    meaning among `ls`: `denote_simp` rewrites with `ls` before it unfolds a call. -/
syntax "denote_equiv" (ppSpace &"allow_recursive")? (" [" Lean.Parser.Tactic.simpLemma,* "]")? :
  tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| denote_equiv $[allow_recursive%$r]? $[[$ls,*]]?) => do
    let (hops, hs) ← denoteIntroCore false r.isSome
    withMainContext do
      let hopsS ← Term.exprToSyntax hops
      let mut all : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) :=
        #[← `(Lean.Parser.Tactic.simpLemma| $hopsS:term)]
      for h in hs do
        let hS ← Term.exprToSyntax h
        all := all.push (← `(Lean.Parser.Tactic.simpLemma| $hS:term))
      all := all ++ (ls.map (·.getElems) |>.getD #[])
      evalTactic (← `(tactic| denote_auto $hopsS [$all,*]))

end Core.Monadic
