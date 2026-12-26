/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Monadic.LeanVCGen.SimpAttr
public import Strata.Languages.Core.Monadic.LeanVCGen.Claims
public import Strata.Languages.Core.Monadic.LeanVCGen.EntryFacts
public import Strata.Languages.Core.Monadic.LeanVCGen.CheckLemmas
public import Strata.Languages.Core.Monadic.LeanVCGen.Annotations
public import Strata.Util.KernelRfl
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.Simp
public meta import Lean.Meta.Tactic.Generalize
public meta import Lean.Meta.Tactic.Split
public meta import Lean.Meta.Tactic.Cases
public meta import Lean.Meta.Tactic.AuxLemma
public meta import Strata.Languages.Core.Monadic.LeanVCGen.SimpAttr
public meta import Strata.Util.KernelRfl

/-! # The closers of the Lean verification modes

The tactics that turn the leaf goals of the generic VC generator into facts about Lean integers
and Booleans, and close them:

- the simp set `lean_wp`: Core's expression-evaluation equations, the check readings, the entry
  facts, the runtime's store and environment definitions, the annotation definitions, and generic
  `Option`/`List`/`Bool` lemmas;
- `vcHyps` simplifies hypotheses with that set, the hypotheses themselves and the operator
  equations instantiated at every environment whose runtime factory is over the generalized
  factory `F`, adds the store facts their evaluations imply, splits conjunctions and existentials
  and substitutes variables; the generator runs it on every hypothesis it introduces;
- `vcLoop` repeats simplification, introduction and splitting on a goal until only leaves remain;
- `lean_vc_gen_factory` generalizes the factory declared before the entry procedure to `F`;
  `lean_vc_prep`, `lean_vc_loop`, `lean_vc_slice`, `lean_vc_closer`, `lean_vc_timed`, and
  `lean_vc_close`, which closes a leaf by the first closer of its chain that succeeds (the chain
  and the limits are stated in `lean_vc_close`'s docstring). Under the option
  `lean_vc.closer_report`, each leaf logs the name of its closer (`norm` when its first step,
  `lean_vc_norm`, closes it).

Of the closers of the chain, `decide +kernel` decides a goal without free variables in the
kernel, and `kernel_rfl` closes an equation whose two sides are equal by unfolding; their proofs
are auxiliary theorems that the kernel checks when the closer runs.

Key definitions: `vcHyps`, `vcLoop`, `lean_vc_close`, `lean_vc_closer`, `lean_vc_gen_factory`,
`lean_vc_prep`.
-/

namespace Core.Monadic.LeanVCGen

open Imperative Imperative.Monadic Lambda

public section

/-! ## The simp set `lean_wp` -/

attribute [lean_wp] closeBlock Outcome.env REnv.ofEnv REnv.toEnv Monadic.RStore.update
  Monadic.RStore.project
  invOf keepOf EntryVal cfgInvOf headAsserts blockAt Body.finalEnv projectStore List.length_cons
  List.length_nil Option.elim_some Option.elim_none
  Core.Specification.postconditionAsserts Calls.defaultAssertEvents Core.defaultAssertEvents
  ListMap.toList ListMap.ofList
  ref_eval denoteEval_eq_some_ref ref_storedTy_int ref_storedTy_bool ref_kind_event
  ref_kind_assert ref_asBool_ofBool ref_ofTy_int ref_ofTy_bool
  eval_fvar_eq eval_intLit_eq eval_boolLit_eq eval_ite_eq
  asInt_ofInt ofInt_tc_eq ofBool_tc_eq ofInt_sort_eq ofBool_sort_eq ofInt_inj ofBool_inj
  ttVal_eq ffVal_eq asInt_eq_some ref_asBool_eq_some
  Option.bind_some Option.bind_none Option.map_some Option.map_none Option.some.injEq
  Option.bind_eq_some_iff Option.map_eq_some_iff Option.isSome_some Option.isSome_none
  Option.ite_none_right_eq_some Option.map_bind Function.comp_apply
  List.forall_mem_cons List.not_mem_nil List.filterMap_cons List.filterMap_nil List.cons.injEq
  List.flatMap_cons List.flatMap_nil id_eq
  Identifier.mk.injEq
  decide_eq_true_eq decide_true decide_false true_implies false_implies implies_true and_true
  true_and and_false false_and and_self not_false_eq_true not_true_eq_false forall_const_type
  exists_eq_right exists_eq_right_right exists_eq_left exists_eq' exists_const exists_false
  ite_true ite_false Bool.false_eq_true ne_eq
  Strata.Semantics.Monadic.Exit.failed.injEq gt_iff_lt ge_iff_le eq_self_iff_true
  LMonoTy.tcons.injEq Procedure.Header.getInoutParams Core.getInoutParams ListMap.keys
  List.filter_cons List.filter_nil List.map_cons List.map_nil List.contains_cons List.contains_nil
  Bool.or_false Bool.or_true Bool.false_or Bool.true_or beq_iff_eq CoreIdent.mkOld
  Bool.and_true Bool.true_and Bool.and_false Bool.false_and Bool.and_self Bool.and_eq_true
  Bool.or_eq_true Bool.or_eq_false_iff Bool.not_true Bool.not_false Bool.not_eq_true'
  decide_eq_decide
  Lambda.LExpr.LExpr.getVars Lambda.LocShape.vars_identifier Lambda.LocShape.children_identifier
  Lambda.LocShape.toVar?_identifier List.attach_nil Lambda.ValStore.Defines List.forall_mem_append
  List.append_nil
  List.nil_append List.cons_append

attribute [lean_wp] preEvents postEvents assertThenAssumeEventsR Calls.checksAtCall storedTys RStore.withOld
  Calls.getInputExprs CallArg.getOutArgs CallArg.getLhs Calls.outputOnlyParams Calls.inoutParams
  inputParams_eq outputParams_eq mkFvar_eq getFvars_eq mkOld_eq ref_isVal_int ref_isVal_bool
  List.find?_nil List.find?_cons forall_eq' forall_eq not_mem_cons_iff true_or or_true false_or
  or_false List.nodup_cons List.nodup_nil List.all_cons List.all_nil Option.isNone_some
  Option.isNone_none Imperative.Body.structured.injEq exists_eq_left' beq_eq_false_iff_ne
  ofInt_inj_ref ofBool_inj_ref Option.not_isSome Option.isNone_iff_eq_none ite_isSome_self

/-! ## Meta code -/

open Lean Meta Elab Tactic

/-- Decides an equation between two closed metadata values in the kernel. Assertion ids compare
    metadata (`keepOf`), and the metadata of a call-site precondition is computed by
    `MetaData.setCallSiteFileRange`, whose definition the elaborator does not unfold, so `simp`
    and `decide` leave such an equation open. The simproc adds the auxiliary theorem
    `¬ a = b` (or `a = b`), proved by `of_decide_eq_false rfl` (or `of_decide_eq_true rfl`), which
    the kernel checks by evaluating the `Decidable` instance, and rewrites the equation to `False`
    (or `True`). An equation with free variables or metavariables, or one the kernel does not
    decide, is left unchanged. -/
simproc reduceMetaDataEq ((_ : Imperative.MetaData Core.Expression) = _) := fun e => do
  let_expr Eq _ a b := e | return .continue
  if a.hasFVar || a.hasMVar || b.hasFVar || b.hasMVar || e.hasLevelParam then return .continue
  let some inst ← (try some <$> Meta.synthInstance (mkApp (mkConst ``Decidable) e) catch _ => pure none)
    | return .continue
  let byKernel (stmt : Expr) (val : Bool) : MetaM (Option Expr) := do
    let env ← getEnv
    let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (toExpr val)
    let pf := mkApp3 (mkConst (if val then ``of_decide_eq_true else ``of_decide_eq_false)) e inst refl
    try
      let n ← withOptions (Elab.async.set · false) (mkAuxLemma [] stmt pf)
      return some (mkConst n)
    catch _ => setEnv env; return none
  if let some h ← byKernel (mkNot e) false then
    return .done { expr := mkConst ``False, proof? := mkApp2 (mkConst ``eq_false) e h }
  if let some h ← byKernel e true then
    return .done { expr := mkConst ``True, proof? := mkApp2 (mkConst ``eq_true) e h }
  return .continue

/-- The operator equations of `EvalLemmas`, each taking `CoreOpsResolve f.factory`. -/
meta def opsLemmas : Array Name :=
  #[``eval_intAdd_eq, ``eval_intSub_eq, ``eval_intMul_eq, ``eval_intDiv_eq, ``eval_intMod_eq,
    ``eval_intLt_eq, ``eval_intLe_eq, ``eval_intGt_eq, ``eval_intGe_eq, ``eval_boolAnd_eq,
    ``eval_boolOr_eq, ``eval_boolImplies_eq, ``eval_boolNot_eq]

/-- The check readings of `CheckLemmas`, each taking `f.factory = F` first. -/
meta def factoryLemmas : Array Name :=
  #[``chkKeep_event_assert_of, ``chkKeep_assert_of, ``chkKeep_event_check_of,
    ``chkKeep_check_of, ``chkOf_event_assume_of, ``chkKeep_event_assume_of]

/-- Whether the local declaration is a hypothesis the simp set uses. -/
meta def isSimpHyp (d : LocalDecl) : MetaM Bool := do
  if d.isImplementationDetail then return false
  isProp d.type

/-- Whether the hypothesis of type `t` is used right to left as a simp lemma: `t` is an equation
`a = b` whose side `a` has no free variables or metavariables and whose side `b` has some, so that
it rewrites toward the closed side. -/
meta def simpHypInv (t : Expr) : Bool :=
  match t.eq? with
  | some (_, a, b) => !a.hasFVar && !a.hasMVar && (b.hasFVar || b.hasMVar)
  | none => false

/-- The simp context of one step: the set `lean_wp`, the hypotheses, each oriented by
`simpHypInv`, and, for every hypothesis `h : e = F` where some hypothesis `hF : CoreOpsResolve F`
holds, the operator equations at `CoreOpsResolve e` and the check readings at `h`. -/
meta def vcSimpCtx : MetaM Simp.Context := do
  let some ext ← getSimpExtension? `lean_wp
    | throwError "lean_wp: the simp set lean_wp is not declared"
  let mut thms ← ext.getTheorems
  let lctx ← getLCtx
  let mut opsHyps : Array (Expr × Expr) := #[]
  for d in lctx do
    if ← isSimpHyp d then
      let t ← instantiateMVars d.type
      if t.isAppOfArity ``CoreOpsResolve 1 then opsHyps := opsHyps.push (t.appArg!, d.toExpr)
  for d in lctx do
    unless ← isSimpHyp d do continue
    let t ← instantiateMVars d.type
    thms ← thms.add (.fvar d.fvarId) #[] d.toExpr (inv := simpHypInv t)
    let some (_, lhs, rhs) := t.eq? | continue
    let some (_, hopsF) := opsHyps.find? (·.1 == rhs) | continue
    let hops ← mkAppM ``Eq.mpr #[← mkAppM ``congrArg #[mkConst ``CoreOpsResolve, d.toExpr], hopsF]
    unless (← inferType hops).isAppOfArity ``CoreOpsResolve 1 && lhs.isApp do continue
    for n in opsLemmas do
      try thms ← thms.add (.other n) #[] (← mkAppM n #[hops]) catch _ => pure ()
    for n in factoryLemmas do
      try thms ← thms.add (.other n) #[] (← mkAppM n #[d.toExpr]) catch _ => pure ()
    try thms ← thms.add (.other ``eval_eq_eq_of) #[] (← mkAppM ``eval_eq_eq_of #[lhs.appArg!])
    catch _ => pure ()
  Simp.mkContext {} #[thms] (← getSimpCongrTheorems)

/-- Simplifies the goal with `vcSimpCtx`; `none` when it is closed. -/
meta def vcSimpTarget (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  try
    let (r, _) ← simpGoal g (← vcSimpCtx) #[← Simp.getSimprocs]
    return r.map (·.2)
  catch ex =>
    if (← ex.toMessageData.toString).startsWith "`simp` made no progress" then return some g
    throw ex

/-- Simplifies the hypotheses `hs` with `vcSimpCtx`, each without itself (`simpGoal` erases the
hypothesis it simplifies from the simp set); `none` when the goal is closed. The context is built
once, and again after a hypothesis is replaced. -/
meta def vcSimpHyps (g : MVarId) (hs : Array FVarId) : MetaM (Option MVarId) := do
  let mut g := g
  let mut ctx? : Option Simp.Context := none
  for h in hs do
    unless (← g.getDecl).lctx.contains h do continue
    let ctx ← match ctx? with
      | some ctx => pure ctx
      | none => g.withContext vcSimpCtx
    let r ← g.withContext do
      try
        let (r, _) ← simpGoal g ctx #[← Simp.getSimprocs] (simplifyTarget := false)
          (fvarIdsToSimp := #[h])
        return r.map (·.2)
      catch ex =>
        if (← ex.toMessageData.toString).startsWith "`simp` made no progress" then return some g
        throw ex
    let some g' := r | return none
    ctx? := if g' == g then some ctx else none
    g := g'
  return some g

/-- Splits the hypothesis `h : ∃ x, P x` of `g`, whose target is a proposition that does not
mention `h`, into a variable `x` and the hypothesis `P x` by `Exists.elim`, and clears `h` when
nothing else mentions it. -/
meta def splitExists (g : MVarId) (h : LocalDecl) (t : Expr) : MetaM MVarId := g.withContext do
  let (α, p) := (t.getArg! 0, t.getArg! 1)
  let tgt ← instantiateMVars (← g.getType)
  let n := match p with | .lam n .. => n | _ => `w
  let body := mkForall n .default α (mkForall `h .default (mkApp p (mkBVar 0)).headBeta tgt)
  let m ← mkFreshExprSyntheticOpaqueMVar body (← g.getTag)
  g.assign (mkApp5 (mkConst ``Exists.elim [← getLevel α]) α p tgt h.toExpr m)
  let (_, g') ← m.mvarId!.introN 2
  g'.tryClear h.fvarId

/-- Splits the conjunctions and existentials among the hypotheses, recursively, without reverting
the goal: `h : A ∧ B` into `A` and `B` (its projections), and `h : ∃ x, P x` into a variable `x`
and `P x` (`splitExists`); `h` is cleared when nothing else mentions it. An existential is split by
`MVarId.cases` when the target mentions it or is not a proposition. `seen` holds the hypotheses
already split that could not be cleared. -/
meta partial def vcCases (g : MVarId) (seen : Array FVarId := #[]) : MetaM (List MVarId) :=
    g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail || seen.contains d.fvarId then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``And 2 then
      let (_, g1) ← g.assertHypotheses #[
        { userName := ← mkFreshBinderNameForTactic `left, type := t.getArg! 0,
          value := mkProj ``And 0 d.toExpr },
        { userName := ← mkFreshBinderNameForTactic `right, type := t.getArg! 1,
          value := mkProj ``And 1 d.toExpr }]
      return ← vcCases (← g1.tryClear d.fvarId) (seen.push d.fvarId)
    if t.isAppOfArity ``Exists 2 then
      let tgt ← instantiateMVars (← g.getType)
      if (← exprDependsOn tgt d.fvarId) || !(← isProp tgt) then
        return ← (← g.cases d.fvarId).toList.flatMapM fun sg => vcCases sg.mvarId seen
      return ← vcCases (← splitExists g d t) (seen.push d.fvarId)
  return [g]

/-- Substitutes every hypothesis `x = e` or `e = x` whose variable `x` is not a Lambda factory
(the generalized factory `F` stays a variable), and clears the hypotheses `True`. -/
meta def vcSubst (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if d.type.isConstOf ``True then
      try g ← g.clear d.fvarId catch _ => pure ()
      continue
    let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
    let isVar (e : Expr) : MetaM Bool := do
      if !e.isFVar then return false
      return !(← whnfR (← inferType e)).isAppOf ``Lambda.FactoryG
    if (← isVar b) || (← isVar a) then
      try g ← g.withContext (subst g d.fvarId) catch _ => pure ()
  return g

/-- The hypotheses of `g` outside `old`. -/
meta def hypsOutside (old : Std.HashSet FVarId) (g : MVarId) : MetaM (Array FVarId) := do
  return (← g.getDecl).lctx.foldl (init := #[]) fun acc d =>
    if old.contains d.fvarId || d.isImplementationDetail then acc else acc.push d.fvarId

/-- For each hypothesis `h : LExpr.denoteEval f σ e = some v` among `hs`, adds the fact that the
store binds every variable of `e` (`LExpr.denoteEval_defines h`). -/
meta def vcDefines (g : MVarId) (hs : Array FVarId) : MetaM MVarId := do
  let mut g := g
  for h in hs do
    g ← g.withContext do
      let some d := (← getLCtx).find? h | return g
      let some (_, lhs, rhs) := (← instantiateMVars d.type).eq? | return g
      unless lhs.isAppOf ``Lambda.LExpr.denoteEval && rhs.isAppOfArity ``Option.some 2 do return g
      try
        let pf ← mkAppM ``Lambda.LExpr.denoteEval_defines #[d.toExpr]
        let (_, g') ← (← g.assert `hdef (← inferType pf) pf).intro1
        return g'
      catch _ => return g
  return g

/-- Processes the hypotheses of `g` outside `old`, for at most `fuel` rounds and until a round
changes none of them: simplifies them, adds the store facts that their evaluations imply
(`vcDefines`, once per hypothesis, tracked in `done`), splits conjunctions and existentials, and
substitutes variables. -/
meta partial def vcHyps (old : Std.HashSet FVarId) (g : MVarId) (done : Std.HashSet FVarId := {})
    (fuel : Nat := 12) : MetaM (List MVarId) := do
  if fuel = 0 then return [g]
  let hs ← hypsOutside old g
  let some g1 ← vcSimpHyps g hs | return []
  let g1 ← vcDefines g1 ((← hypsOutside old g1).filter (!done.contains ·))
  let done := done.insertMany (← hypsOutside old g1)
  let mut out := []
  for g2 in ← vcCases g1 do
    let g3 ← vcSubst g2
    if (← hypsOutside old g3) == hs then out := out ++ [g3]
    else out := out ++ (← vcHyps old g3 done (fuel - 1))
  return out

/-- Introduces one binder; a new hypothesis is processed by `vcHyps`. -/
meta def vcIntro (g : MVarId) : MetaM (List MVarId) := do
  let (h, g1) ← g.intro1
  let isHyp ← g1.withContext do isProp (← h.getType)
  unless isHyp do
    let isProd ← g1.withContext do return (← whnfR (← h.getType)).isAppOfArity ``Prod 2
    unless isProd do return [g1]
    return (← g1.cases h).toList.map (·.mvarId)
  vcHyps (.ofArray (← g.getDecl).lctx.getFVarIds) g1

/-- One step on `g`: the goals it leaves, or `none` when `g` is a leaf. -/
meta def vcStep (g : MVarId) : MetaM (Option (List MVarId)) := g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  if t.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return some []
  if t.isAppOfArity ``And 2 then
    let [g1, g2] ← g.apply (mkConst ``And.intro) | return none
    return some [g1, g2]
  if t.isForall then return some (← vcIntro g)
  if let some gs ← splitTarget? g then return some gs
  return none

/-- Runs `vcStep` and simplification on every goal until only leaves remain. -/
meta partial def vcLoop (g : MVarId) : MetaM (List MVarId) := do
  let some g ← vcSimpTarget g | return []
  match ← vcStep g with
  | none => return [g]
  | some gs => gs.foldlM (init := []) fun acc g' => return acc ++ (← vcLoop g')

/-- Generalizes the factory declared before the procedure (`Program.factoryBeforeProcedure`) in
the goal and every hypothesis to a variable `F`. -/
elab "lean_vc_gen_factory" : tactic => withMainContext do
  let g ← getMainGoal
  let some e := (← instantiateMVars (← g.getType)).find?
      (·.isAppOfArity ``Core.Program.factoryBeforeProcedure 3)
    | throwError "lean_vc_gen_factory: the goal names no Program.factoryBeforeProcedure"
  let (_, _, g') ← g.generalizeHyp #[{ expr := e, xName? := `F }] (← getLCtx).getFVarIds
  replaceMainGoal [g']

/-- Processes the hypotheses `hs` by `vcHyps`. -/
elab "lean_vc_prep" " [" hs:ident,* "]" : tactic => withMainContext do
  let fs ← hs.getElems.mapM fun h => return (← getLocalDeclFromUserName h.getId).fvarId
  let old := Std.HashSet.ofArray ((← getLCtx).getFVarIds.filter (!fs.contains ·))
  replaceMainGoal (← vcHyps old (← getMainGoal))

/-- Reduces the goal to leaf goals by simplification with the simp set `lean_wp`, splitting and
introduction (`vcLoop`). -/
elab "lean_vc_loop" : tactic => do replaceMainGoal (← vcLoop (← getMainGoal))

/-- Runs `tac` within a quarter of the remaining heartbeat limit, counted from now, for the
elaborator and for the kernel checks `tac` runs (the option `maxHeartbeats`, in thousands). A finite
limit gives a slice of at least one heartbeat, and of at least 1 for the option, since 0 means no
limit; exceeding the slice, or the maximum recursion depth, is an error that `first` catches. -/
elab "lean_vc_slice " tac:tacticSeq : tactic => do
  let max := (← readThe Core.Context).maxHeartbeats
  let raw := if max == 0 then 0 else Nat.max (max / 4) 1
  let opt := if max == 0 then 0 else Nat.max (max / 4 / 1000) 1
  withCurrHeartbeats <| withTheReader Core.Context (fun c =>
      { c with maxHeartbeats := raw, options := c.options.set `maxHeartbeats opt })
    (tryCatchRuntimeEx (evalTactic tac) fun ex => do
      if ex.isMaxHeartbeat then throwError "lean_vc_slice: heartbeat slice exceeded"
      else if ex.isMaxRecDepth then throwError "lean_vc_slice: recursion depth exceeded"
      else throw ex)

/-- Whether each leaf closed by `lean_vc_close` logs the name of its closer. -/
register_option lean_vc.closer_report : Bool := {
  defValue := false
  descr := "log the name of the closer of each leaf goal closed by lean_vc_close"
}

/-- Runs `tac` by `lean_vc_slice`; when it succeeds and the option `lean_vc.closer_report` is set,
logs `lean_vc closer: <name>`, the closer report the runtime reads. -/
elab "lean_vc_closer " name:str tac:tacticSeq : tactic => do
  evalTactic (← `(tactic| lean_vc_slice $tac))
  if (← getOptions).getBool `lean_vc.closer_report false then
    logInfo m!"lean_vc closer: {name.getString}"

/-- Runs `tac`; when the option `lean_vc.report` is set, logs the number of goals it leaves and
the time it took, in microseconds, as `lean_vc report: <goals> <microseconds>`, the report the
runtime reads. -/
elab "lean_vc_timed " tac:tacticSeq : tactic => do
  let t0 ← IO.monoNanosNow
  evalTactic tac
  if (← getOptions).getBool `lean_vc.report false then
    let us := ((← IO.monoNanosNow) - t0) / 1000
    logInfo m!"lean_vc report: {(← getGoals).length} {us}"

/-- The simp lemmas of `lean_vc_norm`: a Boolean test that is `false`, or not `true`, is the
negation of its proposition. -/
meta def normLemmas : Array Name :=
  #[``decide_eq_false_iff_not, ``Bool.not_eq_true, ``Bool.not_eq_false]

/-- Rewrites, by `normLemmas`, the hypotheses that mention `decide` and no program
(`Core.Program.mk`), so that `decide P = false` reads `¬P`. When it closes the goal and the option
`lean_vc.closer_report` is set, logs `lean_vc closer: norm`. -/
elab "lean_vc_norm" : tactic => withMainContext do
  let g ← getMainGoal
  let hs ← (← getLCtx).foldlM (init := #[]) fun acc d => do
    unless ← isSimpHyp d do return acc
    let t ← instantiateMVars d.type
    if (t.find? (·.isConstOf ``Decidable.decide)).isSome &&
        (t.find? (·.isConstOf ``Core.Program.mk)).isNone then return acc.push d.fvarId
    return acc
  if hs.isEmpty then return
  let ctx ← Simp.mkContext {} #[← normLemmas.foldlM (·.addConst ·) {}] (← getSimpCongrTheorems)
  let (r, _) ← simpGoal g ctx (simplifyTarget := false) (fvarIdsToSimp := hs)
  match r with
  | none =>
    replaceMainGoal []
    if (← getOptions).getBool `lean_vc.closer_report false then logInfo m!"lean_vc closer: norm"
  | some (_, g') => replaceMainGoal [g']

/-- Closes a leaf goal of the VC generator: first rewrites `decide P = false` to `¬P` in its
hypotheses (`lean_vc_norm`, within a quarter of the heartbeat limit, skipped when it fails), then
runs the first closer that succeeds, each within a quarter of the heartbeat limit and reported under
its name (`lean_vc_closer`): `omega`; `simp +arith` then `omega`; `decide`; `decide +kernel`;
`kernel_rfl`; `grind` with at most two case splits and one E-matching round; `grind +ring` with
`grind`'s default search limits. -/
macro "lean_vc_close" : tactic => `(tactic| (
  try (lean_vc_slice lean_vc_norm)
  all_goals first
  | lean_vc_closer "omega" omega
  | lean_vc_closer "simp_arith_omega" (simp +arith <;> omega)
  | lean_vc_closer "decide" decide
  | lean_vc_closer "decide_kernel" decide +kernel
  | lean_vc_closer "kernel_rfl" kernel_rfl
  | lean_vc_closer "grind" grind (splits := 2) (ematch := 1)
  | lean_vc_closer "grind_ring" grind +ring))

end -- public section

end Core.Monadic.LeanVCGen
