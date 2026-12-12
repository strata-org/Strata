/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicitCallsProc
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.HeapExplicit
import all Strata.Languages.Cortex.HeapExplicitProps
import all Strata.Languages.Cortex.HeapExplicitSim
import all Strata.Languages.Cortex.HeapExplicitNew
import all Strata.Languages.Cortex.HeapExplicitCallsProc

/-! # The lowered allocation of an array simulates the input's

The lowering of `x := new t[n]` writes the length to `$heap$len`, asserts it non-negative,
calls `Heap.new` on `$heap` with the tag of the arrays of `t` (`arrayTagT`), and assumes that
the length of `x` is `$heap$len` and that `$heap` is closed. The call takes `Heap.new`'s
contract, whose postconditions are the conjuncts of `NewArr` that state the allocation, the tag
and the frame; the two assumptions are its conjuncts that state the length and closedness.

## Key results

- `newArray_simulates`: the lowering of an allocation of an array simulates it.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Cortex.Sem

public section

/-- A check runs in a state whose store binds `$heap`, keeping the state, with the events of its
erasure run in that store. -/
theorem check_runs (Γ : UnorderedProgram) {s : CState} {b : Cmd Core.Expression} {v : SemValue}
    {evs : Trace Core.Expression} (hh : s.env.store (ident heapVar) = some v)
    (hev : EvalCmdE Core.Expression s.env.factory s.env.store (eraseCmd Γ b) s.env.store evs) :
    EvalIRCmd Γ s (.cmd b) s evs := by
  cases hr : b.readsHeap
  · exact EvalIRCmd.base hev (fun _ _ h hne => absurd h hne) hr
  · exact .check hr (by rw [heapStore_bound hh]; exact hev)

/-! ## The call of `Heap.new` -/

/-- The postconditions of `Heap.new` hold in a store whose `old h`, `h`, `r` and `t` hold the
heap before an allocation of an array, the heap after it, the new reference and the tag of the
arrays of its element type. -/
private theorem heapNewEnsures_holdArr {Γ : UnorderedProgram} {f : Fac}
    (hm : HeapApiModel (Program.unordered Γ).ctx f)
    {P : Store} {h0 h1 n v tv : SemValue} {m : LMonoTy}
    (hP0 : P ⟨(Core.CoreIdent.mkOld "h").name, ()⟩ = some h0) (hP1 : P ⟨"h", ()⟩ = some h1)
    (hPr : P ⟨"r", ()⟩ = some v) (hPt : P ⟨"t", ()⟩ = some tv)
    (hn : NewArr (Program.unordered Γ).ctx f h0 m n v v h1)
    (htv : apiEval f [] (arrayTagT m) = some tv) :
    ∀ post ∈ heapNewEnsures,
      Core.Expression.eval f P post.cond = some (HasBool.ttVal (P := Core.Expression) f) := by
  obtain ⟨-, hfresh, halloc, htag, hexact, hgrows, hmod, -, -⟩ := hn
  intro post hpost
  have hc := List.mem_map_of_mem (f := (·.cond)) hpost
  rw [heapNewEnsures_lowered] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h | h | h | h <;> rw [h]
  · rw [eval_apiRenameTo (bs := [("$h", h0), ("$o", v)]) (fun x ty hx => ?_)]
    · exact eval_notT hm hfresh
    · simp only [notT, WFLFunc.opExpr, LFunc.opExpr, LFuncDefined.opExpr, allocatedT, apiCall,
        mkApp, List.foldr_cons, List.foldr_nil, apiVar, mkFvar, List.foldl_cons, List.foldl_nil,
        LExpr.freeVars, List.nil_append, List.cons_append, List.mem_cons, Prod.mk.injEq,
        List.not_mem_nil, or_false] at hx
      rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨_, rfl, hP0⟩
      · exact ⟨_, rfl, hPr⟩
  · rw [eval_apiRenameTo (bs := [("$h", h1), ("$o", v)]) (fun x ty hx => ?_)]
    · exact halloc
    · simp only [allocatedT, apiCall, mkApp, List.foldr_cons, List.foldr_nil, apiVar, mkFvar,
        List.foldl_cons, List.foldl_nil, LExpr.freeVars, List.nil_append, List.cons_append,
        List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
      rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨_, rfl, hP1⟩
      · exact ⟨_, rfl, hPr⟩
  · rw [eval_apiRenameTo (bs := [("$o", v), ("$t", tv)]) (fun x ty hx => ?_)]
    · obtain ⟨hvr, -⟩ := allocated_isRef halloc
      obtain ⟨w, hw, hwt⟩ := apiCall_typed (f := f) (bs := [("$o", v)]) (n := "Ref.tag")
        (res := tagTy) (.cons ⟨v, apiEval_var (n := "$o").2 ⟨rfl, hvr.1⟩, hvr⟩ .nil) rfl
      obtain ⟨u, hu, hue⟩ := apiEval_op (f := f) (n := arrayTagName m) (ty := tagTy) rfl
      obtain rfl : u = tv := Option.some.inj ((hue []).symm.trans htv)
      have hw' : apiEval f [("$o", v), ("$t", u)] (tagOfT (apiVar "$o")) = some w :=
        (LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) _ fun y ty hy => by
          simp only [tagOfT, apiCall, mkApp, List.foldr_cons, List.foldr_nil, apiVar, mkFvar,
            List.foldl_cons, List.foldl_nil, LExpr.freeVars, List.nil_append, List.mem_cons,
            Prod.mk.injEq, List.not_mem_nil, or_false] at hy
          obtain ⟨rfl, -⟩ := hy
          rfl).trans hw
      have ht' : apiEval f [("$o", v), ("$t", u)] (apiVar "$t") = some u :=
        apiEval_var (n := "$t").2 ⟨rfl, hu.1⟩
      by_cases hwu : w = u
      · subst hwu
        exact LExpr.denoteEval_eq_true hw' ht'
      · have hff := LExpr.denoteEval_eq_false (m := Core.coreLoc) hw (hue _)
          (((isOfTy_iff rfl).1 hwt).2.trans ((isOfTy_iff rfl).1 hu).2.symm) hwu
        cases SemValue.ofBool_injective (Option.some.inj (hff.symm.trans htag))
    · simp only [LExpr.freeVars, tagOfT, apiCall, mkApp, List.foldr_cons, List.foldr_nil, apiVar,
        mkFvar, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, List.mem_cons,
        Prod.mk.injEq, List.not_mem_nil, or_false] at hx
      rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨_, rfl, hPr⟩
      · exact ⟨_, rfl, hPt⟩
  · rw [eval_apiRenameTo (bs := [("$h", h0), ("$h'", h1), ("$r", v)]) (fun x ty hx => ?_)]
    · obtain ⟨hh0, -⟩ := allocated_typed hfresh
      obtain ⟨hh1, hvr⟩ := allocated_typed halloc
      obtain ⟨x0, rfl⟩ := ofTy_ground hh0
      obtain ⟨x1, rfl⟩ := ofTy_ground hh1
      obtain ⟨xv, rfl⟩ := ofTy_ground hvr
      refine apiEval_newExactly hm fun xo hxo => ?_
      have hoty : IsOfTy f ⟨_, refTy.substTyVars f.tyVarVal, xo⟩ refTy :=
        (isOfTy_iff rfl).2 ⟨rfl, rfl⟩
      have hal : ∀ (xh : SortDenote f.model.tcInterp (heapTy.substTyVars f.tyVarVal)),
          apiHolds f [("$h", ⟨_, _, xh⟩), ("$o", ⟨_, _, xo⟩)]
            (allocatedT (apiVar "$h") (apiVar "$o")) ↔
            f.model.opInterp "Heap.allocated"
              ((heapTy.arrow (refTy.arrow .bool)).substTyVars f.tyVarVal) xh xo = true := fun xh =>
        ⟨fun h => SemValue.ofBool_injective (Option.some.inj (apiEval_allocated.symm.trans h)),
         fun h => apiEval_allocated.trans (by rw [h]; rfl)⟩
      rcases hexact _ hoty ((hal x1).2 hxo) with h | h
      · exact .inl ((hal x0).1 h)
      · exact .inr (eq_of_heq (SemValue.mk.inj h).2.2)
    · simp only [newExactlyApiT, LExpr.noTrigger, impliesT, mkApp, WFLFunc.opExpr, LFunc.opExpr,
        LFuncDefined.opExpr, allocatedT, apiCall, List.foldr_cons, List.foldr_nil, apiVar, mkFvar,
        List.foldl_cons, List.foldl_nil, orT, LExpr.freeVars, List.nil_append, List.append_nil,
        List.cons_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
      rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨_, rfl, hP1⟩
      · exact ⟨_, rfl, hP0⟩
      · exact ⟨_, rfl, hPr⟩
  · rw [eval_apiRenameTo (bs := [("$h", h0), ("$h'", h1)]) (fun x ty hx => ?_)]
    · exact hgrows
    · simp only [growsT, apiCall, mkApp, List.foldr_cons, List.foldr_nil, apiVar, mkFvar,
        List.foldl_cons, List.foldl_nil, LExpr.freeVars, List.nil_append, List.cons_append,
        List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
      rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨_, rfl, hP0⟩
      · exact ⟨_, rfl, hP1⟩
  · rw [eval_apiRenameTo (bs := [("$h", h0), ("$h'", h1)]) (fun x ty hx => ?_)]
    · exact hmod
    · simp only [onlyModifiesT, apiCall, mkApp, List.foldr_cons, List.foldr_nil, apiVar, mkFvar,
        locsNoneT, List.foldl_cons, List.foldl_nil, LExpr.freeVars, List.nil_append,
        List.cons_append, List.append_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at hx
      rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨_, rfl, hP0⟩
      · exact ⟨_, rfl, hP1⟩

/-- The assumptions of `Heap.new`'s postconditions after a call that takes an allocation of an
array hold. -/
private theorem arrEnsures_htrace {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hm : HeapApiModel (Program.unordered Γ).ctx f) {h tv n v h' : SemValue} {m : LMonoTy}
    (hn : NewArr (Program.unordered Γ).ctx f h m n v v h')
    (htv : apiEval f [] (arrayTagT m) = some tv) (u : SemValue) :
    HTrace [] (assumeEnsuresEvents (Program.unordered Γ').ctx heapNew f (newEntry h tv u)
      (newExit h tv u v h')) := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  have hm' : eraseMono (Program.unordered Γ').ctx = eraseMono Γ :=
    eraseMono_congr (Γ₁ := (Program.unordered Γ').ctx) (Γ₂ := Γ) hc hk
  have he := eraseExpr_heapNewEnsures (Γ := (Program.unordered Γ').ctx)
    (hm' ▸ run_eraseMono_heapTy hrun) (hm' ▸ run_eraseMono_refTy hrun)
    (hm' ▸ run_eraseMono_tagTy hrun) (hm' ▸ run_eraseMono_bool hrun)
    (hm' ▸ run_eraseMono_locsTy hrun)
  obtain ⟨h0, h1, hr, ht⟩ := newPost_values (Program.unordered Γ').ctx h tv u v h'
  have hold := heapNewEnsures_holdArr hm h0 h1 hr ht hn htv
  exact assumes_htrace fun p hp => by rw [he p hp]; exact hold p hp

/-- A call of `Heap.new` from a store whose `$heap` holds the heap `h`, on the tag `tv` of
the arrays of `m`, into `x`, whose value `u` is a reference safe in the caller's heap component
`hp` and enters as the value of its output, takes its contract: its outputs get the heap `h'`
and the reference `v`, and the heap component becomes `h'`, which is well tagged, grows the
caller's heap component `hp`, is closed and holds the callee's store safely. -/
private theorem arrNewCall_runs {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    {σ : Store} {hp h tv v h' : SemValue} {ex : Option SemValue} {x : Core.Expression.Ident}
    {m : LMonoTy} {md : MD} (hh : σ (ident heapVar) = some h) {u : SemValue} (hx : σ x = some u)
    (hxn : ident heapVar ≠ x)
    (htv : apiEval f [] (arrayTagT m) = some tv) (hht : IsOfTy f h heapTy)
    (hvt : IsOfTy f v refTy) (hh't : IsOfTy f h' heapTy)
    (hwt : WellTagged (Program.unordered Γ').ctx f h')
    (hgr : ∀ o, IsOfTy f o refTy →
      apiHolds f [("$h", hp), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) →
      apiHolds f [("$h", h'), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")))
    (hus : SafeRef f hp u) (hss : StoreSafe f h' (newExit h tv u v h'))
    (hcl : HeapClosed (Program.unordered Γ').ctx f h')
    (hxt : HasVal.valueOfStoredTy (P := Core.Expression) f σ x v) :
    CallProc (Program.unordered Γ').ctx ⟨⟨σ, f⟩, hp, ex⟩ [ident heapVar, x] heapNewName
      [mkFvar heapVar, arrayTagT m] md ⟨⟨bind (bind σ (ident heapVar) h') x v, f⟩, h', ex⟩
      (requiresEvents (Program.unordered Γ').ctx heapNew md f (newEntry h tv u) ++
        checkEvents (Program.unordered Γ').ctx
          (entryChecks (Program.unordered Γ').ctx heapNew) f (heapStore (newEntry h tv u) hp) ++
        assumeEnsuresEvents (Program.unordered Γ').ctx heapNew f (newEntry h tv u)
          (newExit h tv u v h')) := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  have hm : eraseMono (Program.unordered Γ').ctx = eraseMono Γ :=
    eraseMono_congr (Γ₁ := (Program.unordered Γ').ctx) (Γ₂ := Γ) hc hk
  have hT := hm ▸ run_eraseMono_tagTy hrun
  have hG := callGlobals_heapNew hrun
  have he : eraseExpr (Program.unordered Γ').ctx (arrayTagT m) = arrayTagT m := by
    simp [eraseExpr, arrayTagT, LExpr.replaceUserProvidedType, hT]
  have hev : Core.Expression.eval f σ (eraseExpr (Program.unordered Γ').ctx (arrayTagT m)) =
      some tv := by
    rw [he]
    exact (LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) _ fun y ty hy => by
      simp [arrayTagT, LExpr.freeVars] at hy).trans htv
  have hfp : (Program.unordered Γ').ctx.findProcedure? heapNewName = some heapNew :=
    run_findProcedure_heapNew (Γ := Γ) (Γ' := Γ') hrun
  have htvt : IsOfTy f tv tagTy := by
    obtain ⟨-, τ, hτ, -, rfl⟩ := (LExpr.denoteEval_eq_some_iff (T := Core.CoreLParams)).mp htv
    cases hτ
    exact ⟨rfl, by simp [LTy.toMonoType?, LExpr.denoteEvalResult,
      ground_toMonoTy (τ := tagTy) rfl]⟩
  refine .abstract (outs := [h', v]) (σG := σ) hfp rfl ?frame ?safe ?havoc hh't hwt hgr hss hcl
    (by simp [hxn]) ?read ?back (.cons ⟨h, _, hh, hht, hh't⟩ (.cons hxt .nil)) ?upd
  case frame =>
    obtain ⟨prev, ty, hp', hpt, -⟩ := hxt
    rw [hx] at hp'
    cases hp'
    refine ⟨[], [h, tv], [u], emptyStore, bind (bind emptyStore (ident "h") h) (ident "t") tv,
      by rw [hG]; exact .read_none, by rw [hG]; exact .init_none, ?_, ?_, ?_, ?_⟩
    · refine .eval_some (fun y hy => ?_) ?_ (.eval_some (fun y hy => ?_) hev .eval_none)
      · simp only [HasFvars.getFvars, eraseExpr, mkFvar, LExpr.replaceUserProvidedType,
          Option.map_none, LExpr.LExpr.getVars, List.mem_cons, List.not_mem_nil, or_false] at hy
        subst hy; show (σ (ident heapVar)).isSome = true; rw [hh]; rfl
      · exact LExpr.denoteEval_fvar hh hht.1
      · simp [eraseExpr, arrayTagT, LExpr.replaceUserProvidedType, HasFvars.getFvars,
          LExpr.LExpr.getVars] at hy
    · exact .init_some (bind_init rfl) (.init_some (bind_init (by simp [bind, ident, emptyStore]))
        .init_none)
    · rw [show outOnlyLhs heapNew [ident heapVar, x] = [x] by
        simp [outOnlyLhs, heapNew, ident]]
      exact .read_some hx hpt.1 .read_none
    · rw [show chosenOutputs heapNew = [(ident "r", mono refTy)] by
        simp [chosenOutputs, heapNew, ident]]
      exact .init_some (bind_init (by simp [bind, ident, emptyStore])) .init_none
  case safe =>
    intro y w hy
    simp only [newEntry, bind] at hy
    repeat' split at hy
    all_goals first
      | (cases hy; exact hus)
      | (cases hy; exact safeRef_of_isOfTy htvt (by decide) (by decide) (by decide))
      | (cases hy; exact safeRef_of_isOfTy hht (by decide) (by decide) (by decide))
      | cases hy
  case havoc =>
    obtain ⟨prev, ty, hp', hpt, hvt'⟩ := hxt
    rw [hx] at hp'
    cases hp'
    simp only [Havoc, writtenGlobals_heapNew, List.map_nil, List.nil_append]
    exact .update_some (bind_update (u := h) (by simp [newEntry, bind, ident]))
      ⟨h, mono heapTy, by simp [newEntry, bind, ident], hht, hh't⟩
      (.update_some (bind_update (u := u) (by simp [bind, ident, newEntry]))
        ⟨u, ty, by simp [bind, ident, newEntry], hpt, hvt'⟩ .update_none)
  case read =>
    exact .read_some (by simp [newExit, bind, ident]) hh't.1
      (.read_some (by simp [newExit, bind, ident]) hvt.1 .read_none)
  case upd =>
    exact .update_some (bind_update hh)
      (.update_some (bind_update (u := u) (by simp [bind, Ne.symm hxn, hx])) .update_none)
  case back =>
    exact ⟨[], by rw [hG]; exact .read_none, by rw [hG]; exact .update_none⟩

/-! ## The lowered allocation simulates the input's -/

/-- An allocation of an array of the input is simulated by its lowering, each lowered command
with its checks for the output's constrained variables `vars'`. The lowering runs from a state
related to the input's, whose temporaries `ts` have the prefix `$heap` and include `$heap$len`,
in a factory that is a lawful model of the heap API, and reaches a state
related to the input's after the allocation. The variable the allocation writes holds a
reference, and its length names no variable with the prefix `$heap`. Its events are the input's
with assertions and true assumptions inserted: the assertion that the length is not negative is
the input's, and the assumptions are `Heap.new`'s postconditions and the assumptions of the
length and of closedness, which hold of the heap, the reference and the length of the input's
allocation. -/
theorem newArray_simulates {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    (vars' : List (String × String)) {ts : List (String × LMonoTy)} (hlt : (lenVar, .int) ∈ ts)
    (hpfx : ∀ p ∈ ts, pfx.isPrefixOf p.1)
    {x : Core.Expression.Ident} {ety : Core.Expression.Ty} {n : Expr} {md : MD}
    {s s₁ s' : CState} {evs : Trace Core.Expression} {rv : List String} {cs : List IRCmd}
    (h : EvalIRCmd (Program.unordered Γ).ctx s (.newArray x ety n md) s₁ evs)
    (hcs : lowerCmd Γ rv (.newArray x ety n md) = .ok cs)
    (hx : ¬ pfx.isPrefixOf x.name) (hno : ExprOffHeap (eraseExpr Γ n))
    (hxr : ∀ u, s.env.store x = some u → IsOfTy s.env.factory u refTy)
    (hwf : WellFormedSemanticEval (P := Core.Expression) s.env.factory)
    (hha : HeapApiModel (Program.unordered Γ).ctx s.env.factory)
    (hsafe : StoreSafeComposite s.env.factory s.heap s.env.store)
    (hs : StateRel Γ ts s s') :
    ∃ s₁' evs', RunsNormally (Program.unordered Γ').ctx s'
        (cs.flatMap (checkedCmd (Program.unordered Γ').ctx vars')) s₁' evs' ∧
      HTrace evs evs' ∧ StateRel Γ ts s₁ s₁' := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  obtain ⟨hmc, -, hee⟩ := ctx_erase hrun
  obtain ⟨⟨σ', f'⟩, hp, e'⟩ := s'
  obtain rfl : f' = s.env.factory := hs.factory
  obtain rfl : e' = s.exn := hs.exn
  obtain ⟨m, rfl, rfl⟩ := lowerCmd_newArray hcs
  cases h with
  | @newArray _ _ _ _ _ t nv v r h' σin hty hat _ hlen hnti hna hxs hu =>
  cases hu with
  | update hold hsome hrest =>
  rename_i uₓ
  obtain rfl : m = t := Option.some.inj hty
  have hvr : IsOfTy s.env.factory v refTy := by
    obtain ⟨prev, ty, hp', h1, h2⟩ := hxs
    cases hp'.symm.trans hold
    exact ⟨h2.1, (hxr _ hold).2.trans (h1.2.symm.trans h2.2)⟩
  have hrv := refOf_ref hna.1 hvr
  subst r
  have hna' := hna
  obtain ⟨-, hfresh, halloc, -, -, -, -, hlenA, hclA⟩ := hna'
  obtain ⟨hh0, -⟩ := allocated_typed hfresh
  obtain ⟨hh't, hvt⟩ := allocated_typed halloc
  obtain ⟨tv, htvt, htve⟩ := apiEval_op (f := s.env.factory) (n := arrayTagName m) (ty := tagTy)
    rfl
  have htv : apiEval s.env.factory [] (arrayTagT m) = some tv := htve []
  have hg : AllocGrows s.env.factory s.heap h' := allocGrows_newArr hha hna
  have hI := run_eraseMono_int hrun
  have hR := run_eraseMono_refTy hrun
  have hB := run_eraseMono_bool hrun
  have hH := run_eraseMono_heapTy hrun
  have hlh : ident lenVar ≠ ident heapVar := fun h => by
    have hname := congrArg (fun x : Core.Expression.Ident => x.name) h
    simp only [ident, lenVar, heapVar, readHeapVar] at hname
    exact absurd hname (by decide)
  have hxl : ident lenVar ≠ x := (ne_of_pfx hx "$len").symm
  have hxh : x ≠ ident heapVar := ne_heapVar hx
  -- `$heap$len := n`
  obtain ⟨ul, hul, hult⟩ := hs.temps (lenVar, .int) hlt
  rw [hI] at hult
  let σ₁ := bind σ' (ident lenVar) nv
  have hev : Core.Expression.eval s.env.factory σ' (eraseExpr (Program.unordered Γ').ctx n) =
      some nv := by
    rw [hee, show eraseExpr (Program.unordered Γ).ctx = eraseExpr Γ by
      funext e; unfold eraseExpr; rw [ctx_eraseMono]]
    rw [eval_offHeap hno hs.offHeap]
    simpa [ceval, show eraseExpr (Program.unordered Γ).ctx = eraseExpr Γ by
      funext e; unfold eraseExpr; rw [ctx_eraseMono]] using hlen
  have hE1 : EvalCmdE Core.Expression s.env.factory σ'
      (.set (ident lenVar) (.det (eraseExpr (Program.unordered Γ').ctx n)) md) σ₁ [] :=
    set_runs hwf.var hev hul hult hnti
  obtain ⟨ev₁, r₁, t₁⟩ := set_checked_runs (Γ := (Program.unordered Γ').ctx)
    (ρ := ⟨σ', s.env.factory⟩) (hp := hp) (ex := s.exn) (vars := vars') (e := n) hE1
    (bind_safe (safeRef_of_isOfTy hnti (by decide) (by decide) (by decide)))
  -- `assert [negative-array-length] 0 <= $heap$len`
  have hσ₁h : σ₁ (ident heapVar) = some s.heap := by
    simp only [σ₁, bind, Ne.symm hlh, ↓reduceIte]; exact hs.heap
  have hA := check_runs (Program.unordered Γ').ctx (s := ⟨⟨σ₁, s.env.factory⟩, hp, s.exn⟩)
    (b := .assert "negative-array-length" nonNegT md) hσ₁h
    (by simp only [eraseCmd, mapBaseCmd]; exact .eval_assert)
  have hsv : Event.SameValue (fun _ => True)
      (.assert
        { factory := s.env.factory, store := bindStore [(lenVar, nv)],
          label := "negative-array-length",
          expr := eraseExpr (Program.unordered Γ).ctx nonNegT, metadata := md })
      (.assert
        { factory := s.env.factory, store := σ₁, label := "negative-array-length",
          expr := eraseExpr (Program.unordered Γ').ctx nonNegT, metadata := md }) := by
    refine ⟨rfl, rfl, trivial, rfl, by rw [hee], ?_⟩
    rw [hee]
    refine LExpr.denoteEval_congr (T := Core.CoreLParams) (M := s.env.factory) _ fun y ty hy => ?_
    simp only [eraseExpr, nonNegT, intLeT, intLitT, apiCall, mkApp, mkFvar, List.foldr_cons,
      List.foldr_nil, List.foldl_cons, List.foldl_nil, LExpr.replaceUserProvidedType,
      LExpr.freeVars, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hy
    obtain ⟨⟨z, tz⟩, ⟨rfl, -⟩, rfl, -⟩ := hy
    simp [σ₁, bind, bindStore, ident, lenVar]
  -- the call of `Heap.new`
  have hwt : WellTagged (Program.unordered Γ').ctx s.env.factory h' := by
    rw [wellTagged_lowered hrun]
    exact wellTagged_newArr hs.wellTagged hna
  have hus : SafeRef s.env.factory hp uₓ :=
    ((hsafe x uₓ hold).ref (hxr _ hold)).mono fun o ho ha => (hs.outAlloc o ho).mpr ha
  have hss : StoreSafe s.env.factory h' (newExit s.heap tv uₓ v h') := by
    intro y w hy
    simp only [newExit, newEntry, bind] at hy
    repeat' split at hy
    all_goals first
      | (cases hy; exact safeRef_of_ref hvt (.inr halloc))
      | (cases hy; exact safeRef_of_isOfTy hh't (by decide) (by decide) (by decide))
      | (cases hy; exact safeRef_of_isOfTy htvt (by decide) (by decide) (by decide))
      | (cases hy; exact safeRef_of_isOfTy hh0 (by decide) (by decide) (by decide))
      | (cases hy; exact ((hsafe x _ hold).ref (hxr _ hold)).mono hg)
      | cases hy
  have hcl' : HeapClosed (Program.unordered Γ').ctx s.env.factory h' :=
    heapClosed_congr (Γ₁ := (Program.unordered Γ).ctx) (Γ₂ := (Program.unordered Γ').ctx) hc.symm
      hk.symm (fun t => (run_elemTys hrun t).1) (heapClosed_newArr hha hna)
  have hσ₁x : σ₁ x = some uₓ := by
    simp only [σ₁, bind, Ne.symm hxl, ↓reduceIte]
    exact (hs.offHeap x hx).trans hold
  let σ₄ := bind (bind σ₁ (ident heapVar) h') x v
  have hcall := arrNewCall_runs (md := md) hrun (σ := σ₁) (hp := hp) (ex := s.exn) (h' := h')
    hσ₁h hσ₁x hxh.symm htv hh0 hvt hh't hwt
    (fun o ho ha => hg o ho ((hs.outAlloc o ho).mp ha)) hus hss hcl' (by
      obtain ⟨w, ty, hw, hwt, hvt'⟩ := hxs
      refine ⟨w, ty, ?_, hwt, hvt'⟩
      rw [hσ₁x]; exact hold.symm.trans hw)
  obtain ⟨ev₄, r₄, t₄⟩ := asserts_run (Program.unordered Γ').ctx ⟨σ₄, s.env.factory⟩ h' s.exn _
    (callPostChecks_heapNew hrun vars' [ident heapVar, x] md rfl)
  -- the assumptions of the length and of closedness
  have hσ₄h : σ₄ (ident heapVar) = some h' := by simp [σ₄, bind, Ne.symm hxh]
  have hσ₄x : σ₄ x = some v := by simp [σ₄, bind]
  have hσ₄l : σ₄ (ident lenVar) = some nv := by simp [σ₄, σ₁, bind, hlh, hxl]
  let LE : Expr := .eq Core.coreLoc (lengthT (mkFvar x.name)) (mkFvar lenVar)
  let CE : Expr := closedT (mkFvar heapVar)
  have hLE : Core.Expression.eval s.env.factory σ₄ (eraseExpr (Program.unordered Γ').ctx LE) =
      some (HasBool.ttVal (P := Core.Expression) s.env.factory) := by
    have he : eraseExpr (Program.unordered Γ').ctx LE = LE := by
      simp [LE, ctx_eraseMono, (run_erase hrun).1, eraseExpr, lengthT, apiCall, mkApp,
        LExpr.replaceUserProvidedType, mkFvar, eraseMono_arrow, hR, hI]
    have hl : Core.Expression.eval s.env.factory σ₄ (lengthT (mkFvar x.name)) = some nv := by
      rw [show lengthT (mkFvar x.name) = lengthReadT.substFvarsBy (apiRenameTo [("$o", x.name)])
        from rfl, eval_apiRenameTo (bs := [("$h", h'), ("$o", v)]) (fun y ty hy => ?_)]
      · exact hlenA
      · simp only [lengthReadT, lengthT, apiCall, mkApp, List.foldl, apiVar, mkFvar,
          LExpr.freeVars, List.nil_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
          or_false] at hy
        obtain ⟨rfl, -⟩ := hy
        exact ⟨x.name, rfl, hσ₄x⟩
    rw [he]
    exact LExpr.denoteEval_eq_true hl (LExpr.denoteEval_fvar hσ₄l hnti.1)
  have hCE : Core.Expression.eval s.env.factory σ₄ (eraseExpr (Program.unordered Γ').ctx CE) =
      some (HasBool.ttVal (P := Core.Expression) s.env.factory) := by
    have he : eraseExpr (Program.unordered Γ').ctx CE = CE := by
      simp [CE, ctx_eraseMono, (run_erase hrun).1, eraseExpr, closedT, apiCall, mkApp,
        LExpr.replaceUserProvidedType, mkFvar, eraseMono_arrow, hH, hB]
    rw [he, show CE = (closedT (apiVar "$h")).substFvarsBy (apiRenameTo [("$h", heapVar)])
      from rfl, eval_apiRenameTo (bs := [("$h", h')]) (fun y ty hy => ?_)]
    · exact hha.closed h' hh't hclA
    · simp only [closedT, apiCall, mkApp, List.foldl, apiVar, mkFvar, LExpr.freeVars,
        List.nil_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hy
      obtain ⟨rfl, -⟩ := hy
      exact ⟨heapVar, rfl, hσ₄h⟩
  have hL := check_runs (Program.unordered Γ').ctx (s := ⟨⟨σ₄, s.env.factory⟩, h', s.exn⟩)
    (b := .assume "length" LE md) hσ₄h (by simp only [eraseCmd, mapBaseCmd]; exact .eval_assume)
  have hC := check_runs (Program.unordered Γ').ctx (s := ⟨⟨σ₄, s.env.factory⟩, h', s.exn⟩)
    (b := .assume "Heap.closed" CE md) hσ₄h
    (by simp only [eraseCmd, mapBaseCmd]; exact .eval_assume)
  have hpre : callPreChecks (Program.unordered Γ').ctx heapNewName
      [mkFvar heapVar, arrayTagT m] md = [] := by
    simp [callPreChecks, procConstrained_heapNew hrun]
  have r₄' := RunsNormally.cons (EvalIRCmd.call hcall) rfl r₄
  have hlist : [setTo lenVar n md, IRCmd.cmd (.assert "negative-array-length" nonNegT md),
      IRCmd.call [ident heapVar, x] heapNewName [mkFvar heapVar, arrayTagT m] md,
      IRCmd.cmd (.assume "length" LE md),
      IRCmd.cmd (.assume "Heap.closed" CE md)].flatMap
        (checkedCmd (Program.unordered Γ').ctx vars') =
      checkedCmd (Program.unordered Γ').ctx vars' (setTo lenVar n md) ++
        (IRCmd.cmd (.assert "negative-array-length" nonNegT md) ::
          ((IRCmd.call [ident heapVar, x] heapNewName [mkFvar heapVar, arrayTagT m] md ::
            (callPostChecks (Program.unordered Γ').ctx vars' [ident heapVar, x] heapNewName
              md).map .cmd) ++
            [IRCmd.cmd (.assume "length" LE md), IRCmd.cmd (.assume "Heap.closed" CE md)])) := by
    simp [checkedCmd, checkedBaseCmd, hpre]
  refine ⟨⟨⟨σ₄, s.env.factory⟩, h', s.exn⟩, _,
    hlist ▸ r₁.append (.cons hA rfl (r₄'.append (.cons hL rfl (.cons hC rfl .nil)))), ?trace,
    ?rel⟩
  case trace =>
    have hreq : requiresEvents (Program.unordered Γ').ctx heapNew md s.env.factory
        (newEntry s.heap tv uₓ) = [] := rfl
    have hchk : checkEvents (Program.unordered Γ').ctx
        (entryChecks (Program.unordered Γ').ctx heapNew)
        s.env.factory (heapStore (newEntry s.heap tv uₓ) hp) = [] := by
      rw [entryChecks_heapNew hrun]; rfl
    have te := arrEnsures_htrace hrun hha hna htv uₓ
    have tA : HTrace [] [.assume
        { factory := s.env.factory, store := σ₄, label := "length",
          expr := eraseExpr (Program.unordered Γ').ctx LE, metadata := md },
      .assume
        { factory := s.env.factory, store := σ₄, label := "Heap.closed",
          expr := eraseExpr (Program.unordered Γ').ctx CE, metadata := md }] :=
      .assume hLE (.assume hCE .nil)
    have hall := t₁.append (HTrace.keep hsv (te.append (t₄.append tA)))
    simpa [hreq, hchk, negLenEvents] using hall
  case rel =>
    have hσ₄ : ∀ y : Core.Expression.Ident, ¬ pfx.isPrefixOf y.name → σ₄ y = σin y := by
      intro y hy
      have hyl : y ≠ ident lenVar := ne_of_pfx hy "$len"
      simp only [σ₄, σ₁, bind, ne_heapVar hy, hyl, ↓reduceIte]
      by_cases hyx : y = x
      · subst hyx; simp [hsome]
      · simp only [hyx, ↓reduceIte]
        exact (hs.offHeap y hy).trans (hrest y (Ne.symm hyx)).symm
    refine ⟨rfl, fun y hy => hσ₄ y hy, by simp [σ₄, bind, Ne.symm hxh], fun p hp' => ?_, rfl,
      ⟨hh't, ?_⟩, fun _ _ => .rfl⟩
    · show ∃ u, σ₄ (ident p.1) = some u ∧ IsOfTy s.env.factory u (eraseMono Γ p.2)
      obtain ⟨u, hu, hut⟩ := hs.temps p hp'
      have hpx : ident p.1 ≠ x := fun e => hx (by rw [← e]; exact hpfx p hp')
      by_cases hph : ident p.1 = ident heapVar
      · have hu' : u = s.heap := Option.some.inj (hu.symm.trans (hph ▸ hs.heap))
        subst hu'
        refine ⟨h', by simp [σ₄, bind, hph, Ne.symm hxh], ?_⟩
        rw [isOfTy_unique hut hh0]; exact hh't
      · by_cases hpl : ident p.1 = ident lenVar
        · have hu' : u = ul := Option.some.inj (hu.symm.trans (hpl ▸ hul))
          subst hu'
          refine ⟨nv, by simp [σ₄, σ₁, bind, hpl, hlh, hxl], ?_⟩
          rw [isOfTy_unique hut hult]; exact hnti
        · exact ⟨u, by simp only [σ₄, σ₁, bind, hph, ↓reduceIte, hpx, hpl]; exact hu, hut⟩
    · intro o ho ha
      refine (hwt o ho ha).imp (fun ⟨c', hc', ht⟩ => ⟨c', ?_, ht⟩) id
      rwa [show (Program.unordered Γ').ctx.composites = Γ.composites from hc] at hc'

end -- public section

end Cortex.HeapExplicit
