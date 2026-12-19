/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Cortex.SafeRefsProps
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitProps
import Strata.Languages.Cortex.SemanticsProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalSubst
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalMeta
import all Strata.DL.Lambda.LTy
import all Strata.DL.Lambda.Identifiers
import all Strata.Languages.Cortex.Module
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory

/-! # Derivations of the Cortex relation on small programs

Each example derives the expected steps of the relation `StepCortex` for one shape of
program: a caught throw, an exception raised by a callee with `throws` and caught by the
caller, an uncaught exception in a procedure without `throws`, a virtual call with one
overrider, a field write followed by a read, a call of a procedure whose input is also an
output, as `LowerGlobals` writes a procedure that writes a global, the declaration and
assignment of a variable of the constrained type `int32`, an array allocated, written and read,
an array allocated at an element type without a default value, an element read out of bounds,
the length of an array, covariant arrays, and a caught array. -/

namespace Cortex.Sem.Test

open Imperative

/-- A throw of a safe reference whose class has a covering handler jumps to the handler's
target with the binder, which holds a value of the exception's type, set to the exception,
emitting no event. -/
example {Γ cfg t e md cs tr s v ty blk} {h : Handler}
    (he : ceval Γ s.env.factory s.env.store e = some v) (hsafe : SafeRef s.env.factory s.heap v)
    (hty : semDynTy Γ s.env.factory v = some ty) (hl : List.lookup t cfg.blocks = some blk)
    (hh : blk.handlerFor? Γ ty = some h)
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store h.binder v) :
    StepCortex Γ (EvalIRCmd Γ) (.inBlock cfg t (.throw e md :: cs) tr s) []
      (.atBlock cfg h.target
        ⟨{ s.env with store := s.env.store.update h.binder v }, s.heap, none, s.times⟩) :=
  .cmd_caught (s' := { s with exn := some v }) (EvalIRCmd.throw he hsafe) rfl hty hl hh hst

/-- A callee with `throws`, entered with a store of safe references and, if it is the unwrap
`$nullableRefValue`, with no precondition failing, that ends with the exception `v` makes the
call raise `v`, and the caller's covering handler, whose binder holds a value of the exception's
type, catches it after the callee's events, with the globals copied back and the call's targets
unchanged. -/
example {Γ cfg t lhs n args md cs tr s p σ₀ evs sE v σG ty blk} {h : Handler}
    (hp : Γ.findProcedure? n = some p) (hab : p.isAbstract = false)
    (hcf : CallFrame Γ s.env.factory s.env.store p args lhs σ₀)
    (hσ₀ : StoreSafe s.env.factory s.heap σ₀)
    (hun : n = nullableValueName → ∀ pre ∈ p.requires, pre.free = false →
      Core.Expression.eval s.env.factory (bindHeap σ₀ s.heap) (eraseExpr Γ pre.cond) ≠
        some (HasBool.ffVal (P := Core.Expression) s.env.factory))
    (hrun : RunBody Γ p (CState.init ⟨σ₀, s.env.factory⟩ s.heap) evs (.raised sE v))
    (hnd : lhs.Nodup)
    (hback : GlobalsBack Γ s.env.factory p s.env.store sE.env.store σG)
    (hty : semDynTy Γ s.env.factory v = some ty) (hl : List.lookup t cfg.blocks = some blk)
    (hh : blk.handlerFor? Γ ty = some h)
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory σG h.binder v) :
    StepCortex Γ (EvalIRCmd Γ) (.inBlock cfg t (.call lhs n args md :: cs) tr s)
      (requiresEvents Γ p md s.env.factory (bindHeap σ₀ s.heap) ++
        checkEvents Γ (entryChecks Γ p) s.env.factory (heapStore σ₀ s.heap) ++ evs)
      (.atBlock cfg h.target
        ⟨{ s.env with store := σG.update h.binder v }, sE.heap, none, s.times⟩) :=
  .cmd_caught (EvalIRCmd.call (.raised hp hab hcf hσ₀ hun hrun hnd hback)) rfl hty hl hh hst

/-- An uncaught throw of a safe reference in a procedure without `throws` emits the events of an
escaping exception (`uncaughtEvents`) and returns normally. -/
example {Γ cfg t e md cs tr s v ty blk}
    (he : ceval Γ s.env.factory s.env.store e = some v) (hsafe : SafeRef s.env.factory s.heap v)
    (hty : semDynTy Γ s.env.factory v = some ty) (hl : List.lookup t cfg.blocks = some blk)
    (hh : blk.handlerFor? Γ ty = none) (hthrows : blk.throws = none) :
    StepCortex Γ (EvalIRCmd Γ) (.inBlock cfg t (.throw e md :: cs) tr s)
      (uncaughtEvents Γ s.env.factory s.env.store (.throw e md))
      (.returned { s with exn := none }) :=
  .cmd_uncaught_nothrows (EvalIRCmd.throw he hsafe) rfl hty hl hh hthrows

/-- An uncaught exception raised by a call in a procedure without `throws` emits the
call's events, then the events of an escaping exception (`uncaughtEvents`), and returns
normally. -/
example {Γ cfg t lhs n args md cs tr s s' v evs ty blk}
    (hc : CallProc Γ s lhs n args md s' evs) (hx : s'.exn = some v)
    (hty : semDynTy Γ s.env.factory v = some ty) (hl : List.lookup t cfg.blocks = some blk)
    (hh : blk.handlerFor? Γ ty = none) (hthrows : blk.throws = none) :
    StepCortex Γ (EvalIRCmd Γ) (.inBlock cfg t (.call lhs n args md :: cs) tr s)
      (evs ++ uncaughtEvents Γ s'.env.factory s'.env.store (.call lhs n args md))
      (.returned { s' with exn := none }) :=
  .cmd_uncaught_nothrows (EvalIRCmd.call hc) hx hty hl hh hthrows

/-- A virtual call on a receiver of class `B` emits the checks of its arguments, then runs
the method that dispatch selects for `B`, here its overrider `B$m`. -/
example {Γ lhs r rs md s v s' evs} (hd : Γ.dispatch "A" "m" (tcon "B") = "B$m")
    (hr : ceval Γ s.env.factory s.env.store r = some v)
    (hty : semDynTy Γ s.env.factory v = some (tcon "B"))
    (hc : CallProc Γ s lhs "B$m" (r :: rs) md s' evs) :
    EvalIRCmd Γ s (.virtualCall lhs "A" "m" (r :: rs) md) s'
      (stateCheckEvents Γ (callPreChecks Γ (implName "A" "m") (r :: rs) md) s ++ evs) :=
  .virtualCall hr hty (hd ▸ hc)

/-- In a lawful heap model, after a field write the read `x := obj.f` of the same field of the
same object steps by `baseHeap`, running its erasure in the view of the state, and binds `x` to the
written value. -/
example {Γ s s' x obj rhs f md₁ md₂ m ty v w d} (hm : HeapApiModel Γ s.env.factory)
    (hheap : IsOfTy s.env.factory s.heap heapTy) (hv : IsOfTy s.env.factory v compositeTy)
    (hw : EvalIRCmd Γ s (.writeField obj f rhs md₁) s' [])
    (hobj : ceval Γ s.env.factory s.view obj = some v)
    (hobj' : ceval Γ s.env.factory s'.view obj = some v)
    (hrhs : ceval Γ s.env.factory s.view rhs = some w)
    (hfd : Γ.findField? f = some d) (hx : x ≠ heapIdent) (hh : s.env.store heapIdent = none)
    (hxty : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s'.view x w) :
    EvalIRCmd Γ s' (.cmd (.set (.var x) (.det (.read m (.field obj f) ty)) md₂))
      { s' with env := { s'.env with store := s'.env.store.update x w } } [] := by
  obtain ⟨_, _, _, h', hobj₀, -, hrhs₀, hsw, hfd₀, hty, hwr, -, rfl, -⟩ :=
    EvalIRCmd.writeField_inv hw
  cases hobj.symm.trans hobj₀
  cases hrhs.symm.trans hrhs₀
  cases hfd.symm.trans hfd₀
  have hr := hm.readWriteSame f d (findField?_mem hfd) _ _ _ _ hheap hv hty hwr
  obtain ⟨old, ty', hold, hto, htv⟩ := hxty
  have hu : CState.unview { s with heap := h' } ((CState.view { s with heap := h' }).update x w) =
      s.env.store.update x w := by
    funext z
    by_cases hz : z = heapIdent
    · subst hz; simp [CState.unview, SemanticStore.update, Ne.symm hx]
    · simp [CState.unview, CState.view, SemanticStore.update, hz]
  rw [← hu]
  refine .baseHeap rfl hh ?_ (fun z u hz hne => ?_) (NoLocWrite.setVar _ _ _) ?_
  · simp only [eraseCmd, eraseRhs, eraseExpr, LocExpr.lower, Location.lower, hfd]
    refine EvalCmdE.eval_set ?_ (UpdateState.of_update hold) ⟨old, ty', hold, hto, htv⟩
      (Core.coreEvaluator_WellFormedSemanticEvalVar _)
    rw [← hr]
    let look : Core.Expression.Ident → Option CExpr := fun z =>
      if z = ⟨"$h", ()⟩ then some (.read Core.coreLoc heapIdent none)
      else if z = ⟨"$o", ()⟩ then some (LocExpr.lower Γ obj) else none
    have hs := Lambda.LExpr.denoteEval_substFvarsBy_of_denoteEval (M := s.env.factory)
      (σ := bindStore [("$h", h'), ("$o", v)]) (σ' := CState.view { s with heap := h' }) look
      (readT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst f (fieldMonoTy Γ d)))
      ?_ ?_
    · refine (Lambda.LExpr.denoteEval_eqModuloMeta (T := Core.CoreLParams)
        (Lambda.LExpr.eqModuloMeta_iff (T := Core.CoreLParams) |>.2 ?_)).trans hs
      have he : ∀ e : CExpr, (Lambda.LExpr.replaceMetadata1 Core.coreLoc e).eraseMetadata =
          e.eraseMetadata := by
        intro e
        cases e <;> simp [Lambda.LExpr.replaceMetadata1, Lambda.LExpr.eraseMetadata,
          Lambda.LExpr.replaceMetadata]
      simp only [Lambda.LExpr.eraseMetadata] at he ⊢
      simp [readT, apiCall, Lambda.LExpr.mkApp, apiVar, fieldConst, look,
        Lambda.LExpr.replaceMetadata, he]
    · intro z _ r hz hl
      simp only [readT, apiCall, Lambda.LExpr.mkApp, List.foldr_cons, List.foldr_nil, apiVar,
        fieldConst, Lambda.LExpr.freeVars_app, Lambda.LExpr.freeVars_op,
        Lambda.LExpr.freeVars_read, Lambda.LocShape.toVar?_identifier, Option.toList_some,
        List.map_cons, List.map_nil, Lambda.LExpr.freeVars, Lambda.LocShape.children_identifier,
        List.attach_nil, List.flatMap_nil, List.append_nil, List.append_assoc, List.nil_append,
        List.cons_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hz
      rcases hz with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · simp only [look, ↓reduceIte, Option.some.injEq] at hl
        subst hl
        simp only [bindStore, List.lookup]
        exact ⟨rfl, Lambda.LExpr.denoteEval_fvar (by simp [CState.view])
          (Lambda.LExpr.denoteEval_tc hwr)⟩
      · simp only [Lambda.Identifier.mk.injEq, String.reduceEq, and_true, ↓reduceIte,
          Option.some.injEq, look] at hl
        subst hl
        simp only [bindStore, List.lookup]
        exact ⟨rfl, hobj'⟩
    · intro z _ hz hl
      simp only [readT, apiCall, Lambda.LExpr.mkApp, List.foldr_cons, List.foldr_nil, apiVar,
        fieldConst, Lambda.LExpr.freeVars_app, Lambda.LExpr.freeVars_op,
        Lambda.LExpr.freeVars_read, Lambda.LocShape.toVar?_identifier, Option.toList_some,
        List.map_cons, List.map_nil, Lambda.LExpr.freeVars, Lambda.LocShape.children_identifier,
        List.attach_nil, List.flatMap_nil, List.append_nil, List.append_assoc, List.nil_append,
        List.cons_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hz
      rcases hz with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [look] at hl
  · by_cases hzy : z = x
    · subst hzy
      simp only [SemanticStore.update, ↓reduceIte, Option.some.injEq] at hz
      exact hz ▸ hsw.mono (allocGrows_write hm hfd hheap hv hty hwr)
    · simp only [SemanticStore.update, hzy, ↓reduceIte] at hz
      exact absurd hz hne
  · simp [eraseCmd, Cmd.readsHeap]

/-! ## An input that is also an output -/

/-- The name `g`. -/
def gId : Core.Expression.Ident := ⟨"g", ()⟩

/-- The type `int`. -/
def intTy : Core.Expression.Ty := .forAll [] .int

/-- A body that returns at once. -/
def returnBody : Body :=
  ⟨{ entry := "l", blocks := [("l", { cmds := [], transfer := .finish .empty })] }, [], false, []⟩

/-- `bump(g) returns (g)`, the shape `LowerGlobals` gives a procedure that writes the
global `g`: `g` is both its input and its output. -/
def bump : Procedure :=
  { name := "bump", inputs := [(gId, intTy)], outputs := [(gId, intTy)], throws := none,
    body := some returnBody }

/-- A program with `bump` and no globals. -/
def bumpCtx : UnorderedProgram := { composites := [], procedures := [bump] }

/-- `bumpCtx` has no globals, so a call of `bump` passes none. -/
theorem bump_callGlobals : callGlobals bumpCtx bump = [] := by
  unfold callGlobals; split <;> simp [contractGlobals, bumpCtx]

/-- `bump`'s only output is also an input, so a call chooses no output value. -/
theorem bump_chosenOutputs : chosenOutputs bump = [] := (rfl)

/-- `int` reads as itself in `bumpCtx`. -/
theorem bump_erase : eraseTy bumpCtx intTy = intTy := by
  simp [eraseTy, eraseMono, constrainedValueTy, constrainedBase, bumpCtx, eraseRefs,
    eraseRefsList, isRefName, intTy, UnorderedProgram.findComposite?, Lambda.LMonoTy.int,
    arrayElem?]

/-- The callee's entry store of a call of `bump` with an argument binds `g` to the argument: the
output `g` is also an input, so it starts with no value of its target. -/
theorem bump_callFrame {f σ args v}
    (hargs : EvalExpressions f σ (args.map (eraseExpr bumpCtx)) [v]) :
    CallFrame bumpCtx f σ bump args [gId] (emptyStore.update gId v) := by
  rw [CallFrame, bump_callGlobals]
  refine ⟨[], [v], [], emptyStore, emptyStore.update gId v, .read_none, .init_none, hargs,
    .init_some (.init rfl ?_ fun y hy => ?_) .init_none, ?_, ?_⟩
  · simp [SemanticStore.update]
  · simp [SemanticStore.update, Ne.symm hy]
  · rw [show outOnlyLhs bump [gId] = [] by simp [outOnlyLhs, bump]]; exact .read_none
  · rw [bump_chosenOutputs]; exact .init_none

/-- A call `g := bump(…)` whose argument is an integer and a safe reference, with `g` holding
an integer, returns normally, with no event, and writes the callee's final `g`, the argument,
back to the caller's `g`. -/
example {s args v w} (hargs : EvalExpressions s.env.factory s.env.store
      (args.map (eraseExpr bumpCtx)) [v]) (hv : IsOfTy s.env.factory v .int)
    (hsafe : SafeRef s.env.factory s.heap v)
    (hw : s.env.store gId = some w) (hwt : IsOfTy s.env.factory w .int) :
    CallProc bumpCtx s [gId] "bump" args .empty
      ⟨{ s.env with store := s.env.store.update gId v }, s.heap, s.exn, s.times⟩ [] := by
  have hrun : RunBody bumpCtx bump (CState.init ⟨emptyStore.update gId v, s.env.factory⟩ s.heap) []
      (.returned (CState.init ⟨emptyStore.update gId v, s.env.factory⟩ s.heap)) :=
    .returned rfl (.step _ [] _ [] _ (.base (.fetch (smallStep := cortexConfig)
      (f := s.env.factory)
        (m := (emptyStore.update gId v, s.heap, .init (emptyStore.update gId v) s.heap)) rfl))
      (.step _ [] _ [] _ (.base (.finish (smallStep := cortexConfig) (f := s.env.factory)
        (m := (emptyStore.update gId v, s.heap, .init (emptyStore.update gId v) s.heap))))
          (.refl _)))
  have hup : UpdateStates s.env.store [gId] [v] (s.env.store.update gId v) :=
    .update_some (.update hw (by simp [SemanticStore.update]) fun y hy => by
      simp [SemanticStore.update, Ne.symm hy]) .update_none
  exact CallProc.normal (lhs := [gId]) (n := "bump") (md := .empty) (p := bump)
    (sE := (CState.init ⟨emptyStore.update gId v, s.env.factory⟩ s.heap))
      (σG := s.env.store) rfl rfl
    (bump_callFrame hargs) (storeSafe_empty.update hsafe) (fun h => absurd h (by decide)) hrun
    (by simp) (.read_some (by simp [CState.init, SemanticStore.update]) hv.1 .read_none)
    (by rw [GlobalsBack, bump_callGlobals]; exact ⟨[], .read_none, .update_none⟩)
    (.cons ⟨w, _, hw, hwt, hv⟩ .nil) hup

/-! ## A variable of a constrained type -/

/-- The type `int32`. -/
def int32Ty : Core.Expression.Ty := .forAll [] (.tcons "int32" [])

/-- A program declaring `int32`, a constrained type over `int`, as the Java front end
declares it. -/
def int32Ctx : UnorderedProgram :=
  { composites := [], procedures := [],
    constrained := [{ name := "int32", base := intTy, binder := ⟨"x", ()⟩,
                      constraint := .boolConst Core.coreLoc true }] }

/-- The name `i`. -/
def iId : Core.Expression.Ident := ⟨"i", ()⟩

/-- `int32` reads as its base type `int`. -/
theorem int32_erase : eraseTy int32Ctx int32Ty = intTy := by
  simp [int32Ty, eraseTy, eraseMono, constrainedValueTy, int32Ctx, constrainedBase, eraseRefs,
    eraseRefsList, isRefName, intTy, UnorderedProgram.findComposite?, Lambda.LMonoTy.int,
    arrayElem?]

/-- `init i : int32 := 0` steps: the value `0` of sort `int` is a value of `int32`'s base
type. -/
example {s σ' md} (hvar : WellFormedSemanticEvalVar (P := Core.Expression) s.env.factory)
    (hσ : InitState Core.Expression s.env.store iId
      (Lambda.SemValue.ofInt s.env.factory.model.tcInterp 0) σ') :
    EvalIRCmd int32Ctx s (.cmd (.init iId int32Ty (.det (.intConst Core.coreLoc 0)) md))
      ⟨{ s.env with store := σ' }, s.heap, s.exn, s.times⟩ [] := by
  refine .base (evs := []) ?_ (safe_writes_initState hσ (safeRef_of_isOfTy (t := .int) ⟨rfl, rfl⟩
    (by decide) (by decide) (by decide))) (fun _ _ _ h => nomatch h) rfl
  exact .eval_init Lambda.LExpr.denoteEval_intConst hσ ⟨rfl, by rw [int32_erase]; rfl⟩ hvar

/-- `i := 1` steps on a variable `i` that holds an `int`. -/
example {s σ' md} (hvar : WellFormedSemanticEvalVar (P := Core.Expression) s.env.factory)
    (hi : s.env.store iId = some (Lambda.SemValue.ofInt s.env.factory.model.tcInterp 0))
    (hσ : UpdateState Core.Expression s.env.store iId
      (Lambda.SemValue.ofInt s.env.factory.model.tcInterp 1) σ') :
    EvalIRCmd int32Ctx s (.cmd (.set (.var iId) (.det (.intConst Core.coreLoc 1)) md))
      ⟨{ s.env with store := σ' }, s.heap, s.exn, s.times⟩ [] := by
  refine .base (evs := []) ?_ (safe_writes_updateState hσ
    (safeRef_of_isOfTy (t := .int) ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)))
    (NoLocWrite.setVar _ _ _) rfl
  exact .eval_set Lambda.LExpr.denoteEval_intConst hσ ⟨_, intTy, hi, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ hvar

/-- The block `init i : int32 := 0` runs its declaration followed by the check of the
constraint of `int32` on `i`. -/
example {fr : Fr} {md} (hv : fr.vars = [("i", "int32")]) :
    fr.blockCmds int32Ctx
        { cmds := [.cmd (.init iId int32Ty (.det (.intConst Core.coreLoc 0)) md)],
          transfer := .condGoto (.boolConst Core.coreLoc true) "a" "b" .empty } =
      .cmd (.init iId int32Ty (.det (.intConst Core.coreLoc 0)) md) ::
        (checkOf int32Ctx true "int32" (mkFvar "i") md).map .cmd := by
  simp [Fr.blockCmds, checkedCmd, checkedBaseCmd, checkVar, hv, iId]



/-! ## A chain of constrained types -/

/-- A program declaring `nat = {x : int | 0 <= x}` and `small = {y : nat | y <= 9}`, a
constrained type over a constrained type. -/
def chainCtx : UnorderedProgram :=
  { composites := [], procedures := [],
    constrained := [{ name := "nat", base := intTy, binder := ⟨"x", ()⟩,
                      constraint := mkCall "Int.Le" [intLit 0, mkFvar "x"] },
                    { name := "small", base := .forAll [] (.tcons "nat" []), binder := ⟨"y", ()⟩,
                      constraint := .boolConst Core.coreLoc true }] }

/-- The check of `small` on `i` conjoins the constraints of `nat` and `small` with a conjunction
that has its type, so the condition type checks when its atoms do: here the second atom does and
the first does not, and the conjunction adds no failure of its own. -/
example : pred (semConstrained chainCtx) "small" (mkFvar "i") =
    some (mkAnd (mkCall "Int.Le" [intLit 0, mkFvar "i"]) (.boolConst Core.coreLoc true)) := by
  simp [pred, conjoin, atomsFuel, semConstrained, chainCtx, isCompositeName, isClassName,
    isArrayName, conTyName?, substFvars, mapExpr, intTy, mkCall, mkApp, mkFvar,
    mkOp, intLit]

/-- The conjunction of two typed atoms type checks at `bool`. -/
example : Lambda.LExpr.typeCheck []
    (mkAnd (.boolConst Core.coreLoc true) (.boolConst Core.coreLoc true)) = some .bool := by
  decide +kernel

/-! ## Arrays -/

open Lambda

/-- The name `a`. -/
def aId : Core.Expression.Ident := ⟨"a", ()⟩
/-- The name `x`. -/
def xId : Core.Expression.Ident := ⟨"x", ()⟩

/-- A body that allocates an array of `int` of length `2`. -/
def arrBody : Body :=
  ⟨{ entry := "l",
     blocks := [("l", { cmds := [.newArray aId intTy (.intConst Core.coreLoc 2) .empty],
                        transfer := .finish .empty })] }, [], false, []⟩

/-- A program whose one procedure allocates an array of `int`: its one array type is `int[]`. -/
def arrCtx : UnorderedProgram :=
  { composites := [],
    procedures := [{ name := "main", inputs := [], outputs := [], throws := none,
                     body := some arrBody }] }

/-- The array types of `arrCtx` are `int[]`. -/
theorem arrCtx_arrayTys : arrayTys arrCtx = [arrayTy .int] := by
  simp [arrayTys, procArrayTys, bodyArrayTys, cmdArrayTys, tysArrayTys, monoArrayTys,
    monoArrayTysList, arrCtx, arrBody, intTy, arrayElem?, arrayTy]
  rfl

/-- `int` reads as itself in `arrCtx`. -/
theorem arrCtx_int : eraseMono arrCtx .int = .int := by
  simp [eraseMono, constrainedValueTy, constrainedBase, arrCtx, eraseRefs, eraseRefsList, isRefName,
    arrayElem?, UnorderedProgram.findComposite?, Lambda.LMonoTy.int]

/-- `int` is inhabited in `arrCtx`: it is no constrained type, so every integer satisfies its
constraint. -/
theorem arrCtx_inhabited (f : Fac) : ElemInhabited arrCtx f .int :=
  ⟨SemValue.ofInt f.model.tcInterp 0, by rw [arrCtx_int]; exact ⟨rfl, rfl⟩,
    fun n p hn => by simp [constrainedName?, arrCtx] at hn⟩

/-- The elements of `int[]` are at the type `int`. -/
theorem arrCtx_elem : Lambda.LMonoTy.int ∈ elemTys arrCtx := by
  have h := mem_elemTys (Γ := arrCtx) (t := .int) (by rw [arrCtx_arrayTys]; simp)
  rwa [arrCtx_int] at h

/-- `a := new int[n]; a[i] := w; x := a[i]` in a lawful heap model: the allocation of the array
`v`, the write of the integer `w` at the index `i` and the read of the same
index step, and the read gives `w`. The allocation asserts that its length is not negative, and
the write and the read assert that `i` is within the array's length. -/
example {s : CState} {len idx rhs arr : Expr} {md : MD} {n v h₁ i w h₂ : Lambda.SemValue}
    {σ₁ σ₂ : Store} (hm : HeapApiModel arrCtx s.env.factory)
    (hlen : ceval arrCtx s.env.factory s.env.store len = some n)
    (hn : IsOfTy s.env.factory n .int)
    (hnew : NewArr arrCtx s.env.factory s.heap .int n v h₁)
    (hat : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store aId v)
    (hσ₁ : UpdateState Core.Expression s.env.store aId v σ₁)
    (harr : ceval arrCtx s.env.factory σ₁ arr = some v)
    (hidx : ceval arrCtx s.env.factory σ₁ idx = some i) (hi : IsOfTy s.env.factory i .int)
    (hrhs : ceval arrCtx s.env.factory σ₁ rhs = some w) (hw : IsOfTy s.env.factory w .int)
    (hwr : apiEval s.env.factory [("$h", h₁), ("$o", v), ("$i", i), ("$w", w)] (elemWriteT .int) =
      some h₂)
    (hxt : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory σ₁ xId w)
    (hσ₂ : UpdateState Core.Expression σ₁ xId w σ₂) :
    EvalIRCmd arrCtx s (.newArray aId intTy len md) ⟨{ s.env with store := σ₁ }, h₁, s.exn, s.times⟩
        (negLenEvents arrCtx s.env.factory n md) ∧
      EvalIRCmd arrCtx ⟨{ s.env with store := σ₁ }, h₁, s.exn, s.times⟩
        (.writeElem arr idx rhs intTy md)
        ⟨{ s.env with store := σ₁ }, h₂, s.exn, s.times⟩
        (boundsEvents arrCtx s.env.factory σ₁ h₁ arr idx md ++
          checkEvents arrCtx (checkOf arrCtx true (mangle .int) rhs md) s.env.factory
            (heapStore σ₁ h₁)) ∧
      EvalIRCmd arrCtx ⟨{ s.env with store := σ₁ }, h₂, s.exn, s.times⟩
        (.readElem xId arr idx intTy md)
        ⟨{ s.env with store := σ₂ }, h₂, s.exn, s.times⟩
        (boundsEvents arrCtx s.env.factory σ₁ h₂ arr idx md) := by
  have hmem : arrayTy .int ∈ arrayTys arrCtx := by rw [arrCtx_arrayTys]; simp
  obtain ⟨hv, hh⟩ := HeapExplicit.allocated_isRef hnew.2.1
  have halloc : apiHolds s.env.factory [("$h", h₂), ("$o", v)]
      (allocatedT (apiVar "$h") (apiVar "$o")) :=
    (hm.elemWriteKeepsAllocated _ arrCtx_elem _ _ _ _ _ _ hh hv hi hw hv hwr).trans hnew.2.1
  refine ⟨.newArray rfl hmem (arrCtx_inhabited _) hlen hn hnew hat hσ₁,
    .writeElem harr hnew.2.1 hidx hi hrhs
    (safeRef_of_isOfTy hw (by decide) (by decide) (by decide)) rfl hmem
    (by rw [arrCtx_int]; exact hw) (by rw [arrCtx_int]; exact hwr),
    .readElem harr halloc hidx hi rfl hmem ?_ hxt hσ₂⟩
  rw [arrCtx_int]
  exact hm.elemReadWriteSame _ arrCtx_elem _ _ _ _ _ hh hv hi hw hwr

/-- The allocation of an array puts no condition on its elements: `x := new T[n]` steps with any
heap that allocates the array with its tag and its length, changes no location and is closed,
whatever its elements hold. -/
example {Γ s x ety len md t n v h' σ'} (ht : LTy.toMonoType? ety = some t)
    (hat : arrayTy t ∈ arrayTys Γ) (hinh : ElemInhabited Γ s.env.factory t)
    (hlen : ceval Γ s.env.factory s.env.store len = some n) (hn : IsOfTy s.env.factory n .int)
    (hfresh : apiFails s.env.factory [("$h", s.heap), ("$o", v)]
      (allocatedT (apiVar "$h") (apiVar "$o")))
    (halloc : apiHolds s.env.factory [("$h", h'), ("$o", v)]
      (allocatedT (apiVar "$h") (apiVar "$o")))
    (htag : apiHolds s.env.factory [("$o", v)]
      (.eq Core.coreLoc (tagOfT (apiVar "$o")) (arrayTagT t)))
    (hnew : ∀ o, IsOfTy s.env.factory o compositeTy →
      apiHolds s.env.factory [("$h", h'), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) →
      apiHolds s.env.factory [("$h", s.heap), ("$o", o)]
        (allocatedT (apiVar "$h") (apiVar "$o")) ∨ o = v)
    (hgrows : apiHolds s.env.factory [("$h", s.heap), ("$h'", h')]
      (growsT (apiVar "$h") (apiVar "$h'")))
    (hmod : apiHolds s.env.factory [("$h", s.heap), ("$h'", h')]
      (onlyModifiesT (apiVar "$h") (apiVar "$h'") locsNoneT))
    (hl : apiEval s.env.factory [("$h", h'), ("$o", v)] lengthReadT = some n)
    (hcl : HeapClosed Γ s.env.factory h')
    (hxt : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x v)
    (hu : UpdateState Core.Expression s.env.store x v σ') :
    EvalIRCmd Γ s (.newArray x ety len md) ⟨{ s.env with store := σ' }, h', s.exn, s.times⟩
      (negLenEvents Γ s.env.factory n md) :=
  .newArray ht hat hinh hlen hn ⟨hfresh, halloc, htag, hnew, hgrows, hmod, hl, hcl⟩ hxt hu

/-- An element read whose index is outside the array emits an assertion that the index is within
the array's length, which fails, and the run continues with the value the heap gives at the
index. -/
example {Γ s x arr idx ety md a i t w σ'}
    (ha : ceval Γ s.env.factory s.env.store arr = some a)
    (halloc : apiHolds s.env.factory [("$h", s.heap), ("$o", a)]
      (allocatedT (apiVar "$h") (apiVar "$o")))
    (hidx : ceval Γ s.env.factory s.env.store idx = some i) (hi : IsOfTy s.env.factory i .int)
    (ht : LTy.toMonoType? ety = some t) (hat : arrayTy t ∈ arrayTys Γ)
    (hr : apiEval s.env.factory [("$h", s.heap), ("$o", a), ("$i", i)]
      (elemReadT (eraseMono Γ t)) = some w)
    (hxt : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x w)
    (hu : UpdateState Core.Expression s.env.store x w σ')
    (hout : Core.Expression.eval s.env.factory (heapStore s.env.store s.heap)
      (eraseExpr Γ (inBoundsT arr idx)) =
      some (HasBool.ffVal (P := Core.Expression) s.env.factory)) :
    ∃ e, EvalIRCmd Γ s (.readElem x arr idx ety md)
      ⟨{ s.env with store := σ' }, s.heap, s.exn, s.times⟩
        [.assert e] ∧
      e.label = "index-out-of-range" ∧
      Core.Expression.eval e.factory e.store e.expr =
        some (HasBool.ffVal (P := Core.Expression) s.env.factory) :=
  ⟨_, .readElem ha halloc hidx hi ht hat hr hxt hu, rfl, hout⟩

/-- `x := a.length` reads the length `Array$length` of the array. -/
example {Γ s x arr md a n σ'} (ha : ceval Γ s.env.factory s.env.store arr = some a)
    (halloc : apiHolds s.env.factory [("$h", s.heap), ("$o", a)]
      (allocatedT (apiVar "$h") (apiVar "$o")))
    (hn : apiEval s.env.factory [("$h", s.heap), ("$o", a)] lengthReadT = some n)
    (hxt : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x n)
    (hu : UpdateState Core.Expression s.env.store x n σ') :
    EvalIRCmd Γ s (.arrayLength x arr md) ⟨{ s.env with store := σ' }, s.heap, s.exn, s.times⟩ [] :=
  .arrayLength ha halloc hn hxt hu

/-- Covariant arrays share their elements: in a lawful heap model, the element at `i` of an array
written through `A[]` (the element type `A`) is read back through `B[]` (the element type `B`),
since both classes erase to the same type and the element locations are at the erased type. -/
example {Γ s arr idx rhs md₁ md₂ a w h' x σ' evs}
    (hm : HeapApiModel Γ s.env.factory) (hA : eraseMono Γ (tcon "A") = compositeTy)
    (hB : eraseMono Γ (tcon "B") = compositeTy) (hBt : arrayTy (tcon "B") ∈ arrayTys Γ)
    (hw : EvalIRCmd Γ s (.writeElem arr idx rhs (.forAll [] (tcon "A")) md₁)
      ⟨s.env, h', s.exn, s.times⟩
      evs)
    (ha : ceval Γ s.env.factory s.env.store arr = some a)
    (hrhs : ceval Γ s.env.factory s.env.store rhs = some w)
    (hxt : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x w)
    (hu : UpdateState Core.Expression s.env.store x w σ') :
    EvalIRCmd Γ ⟨s.env, h', s.exn, s.times⟩ (.readElem x arr idx (.forAll [] (tcon "B")) md₂)
      ⟨{ s.env with store := σ' }, h', s.exn, s.times⟩
      (boundsEvents Γ s.env.factory s.env.store h' arr idx md₂) := by
  cases hw with
  | writeElem ha' hal hidx hi hrhs' _ ht hat hwt hwr =>
    cases ha.symm.trans ha'
    cases hrhs.symm.trans hrhs'
    cases ht
    rw [hA] at hwt hwr
    obtain ⟨hh, hav, -⟩ := write_typed rfl hwr
    have hmem := mem_elemTys hat
    rw [hA] at hmem
    have hal' := (hm.elemWriteKeepsAllocated _ hmem _ _ _ _ _ _ hh hav hi hwt hav hwr).trans hal
    refine .readElem ha hal' hidx hi rfl hBt ?_ hxt hu
    rw [hB]
    exact hm.elemReadWriteSame _ hmem _ _ _ _ _ hh hav hi hwt hwr

/-- A thrown array is caught by a handler of its type, such as one of `java.lang.Object`, which
covers every array type: handlers read the exception's type (`semDynTy`), not only its class. The
handler's binder holds a value of the array's type. -/
example {Γ cfg t e md cs tr s v el blk} {h : Handler}
    (he : ceval Γ s.env.factory s.env.store e = some v) (hsafe : SafeRef s.env.factory s.heap v)
    (hty : semDynTy Γ s.env.factory v = some (arrayTy el))
    (hl : List.lookup t cfg.blocks = some blk) (hh : blk.handlerFor? Γ (arrayTy el) = some h)
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store h.binder v) :
    StepCortex Γ (EvalIRCmd Γ) (.inBlock cfg t (.throw e md :: cs) tr s) []
      (.atBlock cfg h.target
        ⟨{ s.env with store := s.env.store.update h.binder v }, s.heap, none, s.times⟩) :=
  .cmd_caught (s' := { s with exn := some v }) (EvalIRCmd.throw he hsafe) rfl hty hl hh hst

end Cortex.Sem.Test
