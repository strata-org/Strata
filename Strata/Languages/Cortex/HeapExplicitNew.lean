/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicitSim
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.HeapExplicit
import all Strata.Languages.Cortex.HeapExplicitProps
import all Strata.Languages.Cortex.HeapExplicitSim
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryWF
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.Denote.LExprDenoteCompute

/-! # The lowered allocation simulates the input's

An allocation `x := new C(…)` of the input is lowered to `$heap$new := $heap`, a call of the
bodiless `Heap.new` by its contract, `$heap := $heap$new`, and, when `C` has fields,
`$heap$obj := x` followed by the write of each field (`writeCmds`). The contract call takes the
input's allocation (`NewObj`): `Heap.new`'s outputs get the input's heap after the allocation
and its new reference, and its free postconditions, which the call assumes, hold of them. The
lowered writes then take the input's writes (`NewWrites`).

## Key results

- `apiEval_allocated`: `Heap.allocated` evaluates to the model's operator.
- `apiRenameTo`, `eval_apiRenameTo`: an API term with its variables renamed evaluates as the
  term over the values the store gives the renamed variables.
- `heapClosed_congr`: closedness reads only the composites and the constrained types.
- `assumes_htrace`: the assumptions of postconditions that hold, after a call that takes a
  contract, are inserted assumptions.
- `new_simulates`: the lowered allocation, with its constraint checks, runs from a state
  related to the input's and reaches one related to the input's after the allocation, with
  the input's events up to inserted assertions and assumptions that hold.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Cortex.Sem

public section

/-- A variable bound to a value reads that value. -/
private theorem fvarVal_bindStore {f : Fac} {bs : List (String × SemValue)} {n : String} {s : LSort}
    {x : SortDenote f.model.tcInterp s} (h : bs.lookup n = some ⟨_, s, x⟩) :
    (letI := f.model.allInhabited
     ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp (bindStore bs) ⟨n, ()⟩ s) = x := by
  simp only [ValStore.fvarVal, bindStore, h, Option.bind_some]
  exact congrArg (Option.getD · _) (SemValue.read_self ⟨_, s, x⟩)

/-- A ground type is the type of its sort. -/
private theorem ground_toMonoTy {τ : LMonoTy} (h : τ.IsGround) (ρ : TyVarVal) :
    (τ.substTyVars ρ).toMonoTy = τ := by
  rw [h.substTyVars_eq ρ refTyVarVal]; exact h

/-- `Heap.allocated(h, o)` evaluates to the model's operator on the heap and the reference. -/
theorem apiEval_allocated {f : Fac} {xh : SortDenote f.model.tcInterp (heapTy.substTyVars
    f.tyVarVal)}
    {xo : SortDenote f.model.tcInterp (refTy.substTyVars f.tyVarVal)} :
    apiEval f [("$h", ⟨_, _, xh⟩), ("$o", ⟨_, _, xo⟩)] (allocatedT (apiVar "$h") (apiVar "$o")) =
      some (SemValue.ofBool f.model.tcInterp
        (f.model.opInterp "Heap.allocated" ((heapTy.arrow (refTy.arrow .bool)).substTyVars
            f.tyVarVal) xh xo)) := by
  letI := f.model.allInhabited
  refine (LExpr.denoteEval_eq_mk_iff (M := f) (τ := .bool) rfl).mpr
    ⟨fun x hx => ?hd, LExpr.typeCheck_to_HasTypeA rfl, Lambda.denote_eq_of_Denotes (v := ?v) ?hw
        ?hv⟩
  case hd =>
    simp only [allocatedT, apiCall, mkApp, List.foldr_cons, List.foldr_nil, apiVar, mkFvar,
        List.foldl_cons, List.foldl_nil, LExpr.LExpr.getVars, List.nil_append, List.cons_append,
            List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  case hw =>
    simp only [allocatedT, apiCall, mkApp, apiVar, mkFvar, List.foldl, List.foldr,
      LExpr.annotateFvars, ValStore.ann, bindStore, List.lookup, String.reduceBEq, BEq.rfl,
      Option.map, ground_toMonoTy (τ := heapTy) rfl, ground_toMonoTy (τ := refTy) rfl]
    exact Denotes.app .nil (aty := refTy) (h_fn := LExpr.typeCheck_to_HasTypeA rfl)
      (h_arg := LExpr.typeCheck_to_HasTypeA rfl)
      (Denotes.app .nil (aty := heapTy) (h_fn := LExpr.typeCheck_to_HasTypeA rfl)
        (h_arg := LExpr.typeCheck_to_HasTypeA rfl) (.op .nil) (.fvar .nil)) (.fvar .nil)
  case hv =>
    have h1 := fvarVal_bindStore (f := f) (bs := [("$h", ⟨_, _, xh⟩), ("$o", ⟨_, _, xo⟩)])
      (n := "$h") (x := xh) rfl
    have h2 := fvarVal_bindStore (f := f) (bs := [("$h", ⟨_, _, xh⟩), ("$o", ⟨_, _, xo⟩)])
      (n := "$o") (x := xo) rfl
    simp only [h1, h2]


/-- `Heap.new_exactly` over the API's variables: every reference allocated in `$h'` is allocated
in `$h` or is `$r`. -/
private def newExactlyApiT : Expr :=
  .quant Core.coreLoc .all "o" (some refTy) (LExpr.noTrigger Core.coreLoc)
    (impliesT (allocatedT (apiVar "$h'") (.bvar Core.coreLoc 0))
      (orT (allocatedT (apiVar "$h") (.bvar Core.coreLoc 0))
        (.eq Core.coreLoc (.bvar Core.coreLoc 0) (apiVar "$r"))))

/-- `Heap.new_exactly` holds when the model's `Heap.allocated` allocates in `$h'` only what it
allocates in `$h` and `$r`. -/
private theorem apiEval_newExactly {Γ : UnorderedProgram} {f : Fac} (hm : HeapApiModel Γ f)
    {x0 x1 : SortDenote f.model.tcInterp (heapTy.substTyVars f.tyVarVal)}
    {xv : SortDenote f.model.tcInterp (refTy.substTyVars f.tyVarVal)}
    (hex : ∀ xo, f.model.opInterp "Heap.allocated"
        ((heapTy.arrow (refTy.arrow .bool)).substTyVars f.tyVarVal) x1 xo = true →
      f.model.opInterp "Heap.allocated"
        ((heapTy.arrow (refTy.arrow .bool)).substTyVars f.tyVarVal) x0 xo = true ∨ xo = xv) :
    apiEval f [("$h", ⟨_, _, x0⟩), ("$h'", ⟨_, _, x1⟩), ("$r", ⟨_, _, xv⟩)] newExactlyApiT =
      some (HasBool.ttVal (P := Core.Expression) f) := by
  letI := f.model.allInhabited
  have hor : (boolOrFunc (T := Core.CoreLParams)).opExpr =
      .op default ⟨"Bool.Or", default⟩ (some (LMonoTy.arrow .bool (.arrow .bool .bool))) := rfl
  have himp : (boolImpliesFunc (T := Core.CoreLParams)).opExpr =
      .op default ⟨"Bool.Implies", default⟩ (some (LMonoTy.arrow .bool (.arrow .bool .bool))) := rfl
  have tc {Δ : List LMonoTy} {e : Expr} {τ : LMonoTy} (h : LExpr.typeCheck Δ e = some τ) :
      e.HasTypeA Δ τ := LExpr.typeCheck_to_HasTypeA h
  let bs : List (String × SemValue) := [("$h", ⟨_, _, x0⟩), ("$h'", ⟨_, _, x1⟩), ("$r", ⟨_, _, xv⟩)]
  let fv := ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp (bindStore bs)
  let A (n : String) (x : TyDenote f.model.tcInterp f.tyVarVal refTy) : Bool :=
    f.model.opInterp "Heap.allocated" ((heapTy.arrow (refTy.arrow .bool)).substTyVars f.tyVarVal)
      (fv ⟨n, ()⟩ (heapTy.substTyVars f.tyVarVal)) x
  let F (x : TyDenote f.model.tcInterp f.tyVarVal refTy) : Bool :=
    f.model.opInterp "Bool.Implies" ((LMonoTy.arrow .bool (.arrow .bool .bool)).substTyVars
        f.tyVarVal)
      (A "$h'" x) (f.model.opInterp "Bool.Or"
        ((LMonoTy.arrow .bool (.arrow .bool .bool)).substTyVars f.tyVarVal) (A "$h" x)
        (@decide (x = fv ⟨"$r", ()⟩ (refTy.substTyVars f.tyVarVal)) (Classical.propDecidable _)))
  refine (LExpr.denoteEval_eq_mk_iff (M := f) (τ := .bool) rfl).mpr
    ⟨fun x hx => ?hd, LExpr.typeCheck_to_HasTypeA rfl,
      Lambda.denote_eq_of_Denotes (Denotes.all_decide (f := F) (h_body := by exact tc rfl)
        fun x => ?body) ?hv⟩
  case body =>
    simp only [impliesT, orT, himp, hor, allocatedT, apiCall,
      mkApp, apiVar, mkFvar, List.foldl, List.foldr, LExpr.annotateFvars, ValStore.ann, bindStore,
      List.lookup, String.reduceBEq, BEq.rfl, Option.map, ground_toMonoTy (τ := heapTy) rfl,
      ground_toMonoTy (τ := refTy) rfl]
    have dalloc (n : String) : Denotes f.model.tcInterp f.model.opInterp fv f.tyVarVal
        (.cons x .nil) (allocatedT (.fvar Core.coreLoc ⟨n, ()⟩ (some heapTy)) (.bvar Core.coreLoc
            0))
        .bool (tc rfl) (A n x) :=
      Denotes.app _ (aty := refTy) (h_fn := by exact tc rfl) (h_arg := by exact tc rfl)
        (Denotes.app _ (aty := heapTy) (h_fn := by exact tc rfl) (h_arg := by exact tc rfl)
          (.op _) (.fvar _)) Denotes.bvar_zero
    exact Denotes.app _ (aty := .bool) (h_fn := by exact tc rfl) (h_arg := by exact tc rfl)
      (Denotes.app _ (aty := .bool) (h_fn := by exact tc rfl) (h_arg := by exact tc rfl) (.op _)
        (dalloc "$h'"))
      (Denotes.app _ (aty := .bool) (h_fn := by exact tc rfl) (h_arg := by exact tc rfl)
        (Denotes.app _ (aty := .bool) (h_fn := by exact tc rfl) (h_arg := by exact tc rfl) (.op _)
          (dalloc "$h"))
        (Denotes.eq_decide (h1 := by exact tc rfl) (h2 := by exact tc rfl) Denotes.bvar_zero
          (.fvar _)))
  case hd =>
    simp only [newExactlyApiT, LExpr.noTrigger, impliesT, mkApp, himp, allocatedT, apiCall,
        List.foldr_cons, List.foldr_nil, apiVar, mkFvar, List.foldl_cons, List.foldl_nil, orT, hor,
            LExpr.LExpr.getVars, List.nil_append, List.append_nil, List.cons_append, List.mem_cons,
                List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  case hv =>
    have e1 := fvarVal_bindStore (f := f) (bs := bs) (n := "$h'") (x := x1) rfl
    have e0 := fvarVal_bindStore (f := f) (bs := bs) (n := "$h") (x := x0) rfl
    have er := fvarVal_bindStore (f := f) (bs := bs) (n := "$r") (x := xv) rfl
    refine @decide_eq_true _ (Classical.propDecidable _) fun x => ?_
    have himp' : ∀ a b : Bool, (f.model.opInterp "Bool.Implies"
        ((LMonoTy.bool.arrow (LMonoTy.bool.arrow LMonoTy.bool)).substTyVars f.tyVarVal) a b : Bool)
        = (!a || b) := hm.boolImplies
    have hor' : ∀ a b : Bool, (f.model.opInterp "Bool.Or"
        ((LMonoTy.bool.arrow (LMonoTy.bool.arrow LMonoTy.bool)).substTyVars f.tyVarVal) a b : Bool)
        = (a || b) := hm.boolOr
    simp only [F, A, fv, e1, e0]
    refine (himp' _ _).trans ?_
    rcases Bool.eq_false_or_eq_true (f.model.opInterp "Heap.allocated"
        ((heapTy.arrow (refTy.arrow .bool)).substTyVars f.tyVarVal) x1 x) with h1 | h1
    · rw [h1, Bool.not_true]
      refine (hor' _ _).trans ?_
      rcases hex x h1 with h | h
      · rw [h]; rfl
      · rw [@decide_eq_true _ (Classical.propDecidable _) (h.trans er.symm)]
        exact Bool.or_true _
    · rw [h1, Bool.not_false]; rfl

/-- A renaming of API variables to variables of a store. -/
def apiRenameTo (m : List (String × String)) : Core.Expression.Ident → Option Expr :=
  fun x => (m.lookup x.name).map mkFvar

/-- An API term with its variables renamed by `m` evaluates in a store `σ` that binds each
renamed variable to the value `bs` binds the API variable to, as the term with `bs`. -/
theorem eval_apiRenameTo {f : Fac} {σ : Store} {e : Expr} {m : List (String × String)}
    {bs : List (String × SemValue)}
    (hfv : ∀ x ty, (x, ty) ∈ e.freeVars → ∃ y, m.lookup x.name = some y ∧
      σ ⟨y, ()⟩ = bs.lookup x.name) :
    Core.Expression.eval f σ (e.substFvarsBy (apiRenameTo m)) = apiEval f bs e := by
  refine LExpr.denoteEval_substFvarsBy (T := Core.CoreLParams) (M := f) _ e
    (fun x ty r hx hl => .inl ?_) (fun x ty hx hl => ?_)
  · obtain ⟨y, hy, hσ⟩ := hfv x ty hx
    simp only [apiRenameTo, hy, Option.map_some, Option.some.injEq] at hl
    subst hl
    exact ⟨_, _, _, rfl, hσ⟩
  · obtain ⟨y, hy, -⟩ := hfv x ty hx
    simp [apiRenameTo, hy] at hl

/-- `Heap.new`'s postconditions, each the API term of `NewObj` renamed to `Heap.new`'s
parameters: `$h` to `old h` or `h`, `$h'` to `h`, `$o` and `$r` to `r`, `$t` to `t`. -/
private theorem heapNewEnsures_lowered :
    heapNewEnsures.map (·.cond) =
      [(notT (allocatedT (apiVar "$h") (apiVar "$o"))).substFvarsBy
          (apiRenameTo [("$h", (Core.CoreIdent.mkOld "h").name), ("$o", "r")]),
       (allocatedT (apiVar "$h") (apiVar "$o")).substFvarsBy
          (apiRenameTo [("$h", "h"), ("$o", "r")]),
       (LExpr.eq Core.coreLoc (tagOfT (apiVar "$o")) (apiVar "$t")).substFvarsBy
          (apiRenameTo [("$o", "r"), ("$t", "t")]),
       newExactlyApiT.substFvarsBy
          (apiRenameTo [("$h", (Core.CoreIdent.mkOld "h").name), ("$h'", "h"), ("$r", "r")]),
       (growsT (apiVar "$h") (apiVar "$h'")).substFvarsBy
          (apiRenameTo [("$h", (Core.CoreIdent.mkOld "h").name), ("$h'", "h")]),
       (onlyModifiesT (apiVar "$h") (apiVar "$h'") locsNoneT).substFvarsBy
          (apiRenameTo [("$h", (Core.CoreIdent.mkOld "h").name), ("$h'", "h")])] := (rfl)

/-- The postconditions of `Heap.new` hold in a store whose `old h`, `h`, `r` and `t` hold the
heap before an allocation of `Γ`, the heap after it, the new reference and its tag. -/
private theorem heapNewEnsures_hold {Γ : UnorderedProgram} {f : Fac}
    (hm : HeapApiModel (Program.unordered Γ).ctx f)
    {P : Store} {h0 h1 u v tv : SemValue} {c : TypeName}
    (hP0 : P ⟨(Core.CoreIdent.mkOld "h").name, ()⟩ = some h0) (hP1 : P ⟨"h", ()⟩ = some h1)
    (hPr : P ⟨"r", ()⟩ = some v) (hPt : P ⟨"t", ()⟩ = some tv)
    (hn : NewObj f h0 c u v h1)
    (htv : apiEval f [] (tagConst c) = some tv) :
    ∀ post ∈ heapNewEnsures,
      Core.Expression.eval f P post.cond = some (HasBool.ttVal (P := Core.Expression) f) := by
  obtain ⟨-, hfresh, halloc, htag, hexact, hgrows, hmod⟩ := hn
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
      obtain ⟨u, hu, hue⟩ := apiEval_op (f := f) (n := s!"{c}$Tag") (ty := tagTy) rfl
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
      have hoty : IsOfTy f ⟨_, refTy.substTyVars f.tyVarVal, xo⟩ refTy := (isOfTy_iff rfl).2 ⟨rfl,
          rfl⟩
      have hal : ∀ (xh : SortDenote f.model.tcInterp (heapTy.substTyVars f.tyVarVal)),
          apiHolds f [("$h", ⟨_, _, xh⟩), ("$o", ⟨_, _, xo⟩)] (allocatedT (apiVar "$h") (apiVar
              "$o")) ↔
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

/-- `old ` followed by a name is none of `h`, `r` and `t`. -/
private theorem old_ne {g n : String} (hn : n.length < 4) : "old " ++ g ≠ n := fun h => by
  have hlen := congrArg String.length h
  rw [String.length_append] at hlen
  have h4 : "old ".length = 4 := rfl
  omega

/-- `Heap.new`'s contract reads no global but `old h`. -/
private theorem contractReads_heapNew (gs : List String)
    (hg : (Core.CoreIdent.mkOld "h").name ∉ gs) :
    heapNew.contractReads gs = [] := by
  unfold Procedure.contractReads
  refine List.filter_eq_nil_iff.mpr fun g hgs => ?_
  rcases Classical.em (g = "h" ∨ g = "r") with hp | hp
  · rcases hp with rfl | rfl <;> simp [heapNew, ident]
  simp only [heapNew, heapNewEnsures, notT, WFLFunc.opExpr, LFunc.opExpr, LFuncDefined.opExpr,
      allocatedT, apiCall, mkApp, List.foldr_cons, List.foldr_nil, mkFvar, List.foldl_cons,
          List.foldl_nil, tagOfT, LExpr.noTrigger, impliesT, orT, growsT, onlyModifiesT, locsNoneT,
              List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.contains_eq_mem,
                  List.mem_cons, List.not_mem_nil, or_false, Bool.decide_or, Bool.not_or,
                      HasFvars.getFvars, List.mem_map, List.any_cons, LExpr.LExpr.getVars,
                          exists_eq_or_imp, exists_eq_left, List.append_nil, List.any_nil,
                              Bool.or_false, Bool.or_self, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
                                  Bool.not_true, decide_eq_false_iff_not, Bool.or_eq_true,
                                      decide_eq_true_eq, not_and, not_or, and_imp]
  intro h1 h2 _ h4
  have a : (Core.CoreIdent.mkOld "h").name ≠ g := fun e => hg (e ▸ hgs)
  have b (n : String) (hn : n.length < 4) : n ≠ (Core.CoreIdent.mkOld g).name :=
    fun e => old_ne hn e.symm
  have c : (Core.CoreIdent.mkOld "h").name ≠ (Core.CoreIdent.mkOld g).name :=
    fun e => h1 ((String.append_right_inj _).mp e).symm
  have hh := b "h" (by decide)
  have hr := b "r" (by decide)
  have ht := b "t" (by decide)
  repeat' constructor
  all_goals first | exact Bool.false_ne_true | exact a | exact c | exact hh | exact hr | exact ht |
    exact fun e => h1 e.symm | exact fun e => h2 e.symm | exact fun e => h4 e.symm

/-- The output's globals have no global `old h`. -/
private theorem run_noOldH {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    (Core.CoreIdent.mkOld "h").name ∉ (Program.unordered Γ').ctx.globals.map (·.1.name) := by
  have hc := run_heapNewClean hrun
  obtain ⟨_, -, rfl⟩ := run_ok hrun
  simp only [heapNewClean, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    beq_iff_eq] at hc
  simp only [Program.ctx, List.map_append, List.mem_append, List.mem_map, List.mem_singleton,
    not_or, not_exists, not_and]
  refine ⟨fun g hg he => hc.2 g hg he, ?_⟩
  intro p hp e
  subst hp
  exact absurd e (by decide)

/-- A call of `Heap.new` passes no global. -/
private theorem callGlobals_heapNew {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    callGlobals (Program.unordered Γ').ctx heapNew = [] := by
  have hr := contractReads_heapNew _ (run_noOldH hrun)
  unfold callGlobals contractGlobals
  simp only [show (heapNew.body.isNone && heapNew.modifies.isSome) = true from rfl,
    ↓reduceIte, hr]
  simp [heapNew, Procedure.modifiesOf]

/-- `Heap.new` writes no global. -/
private theorem writtenGlobals_heapNew (Γ₀ : UnorderedProgram) :
    writtenGlobals Γ₀ heapNew = [] := by
  simp [writtenGlobals, heapNew, Procedure.modifiesOf]

/-- `Heap.new`'s parameters have no constrained type in the output. -/
private theorem procConstrained_heapNew {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    procConstrained (Program.unordered Γ').ctx heapNewName = ([none, none], [none, none]) := by
  have hc := run_heapNewClean hrun
  have hH := run_not_declares hrun "Heap" (by simp [declaredNames, apiTypes])
  obtain ⟨_, -, rfl⟩ := run_ok hrun
  simp only [heapNewClean, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    Bool.or_eq_true, beq_iff_eq, not_or] at hc
  have hHc : ∀ c ∈ Γ.constrained, c.name ≠ "Heap" := fun c hc' he =>
    hH (by simp only [programNames, List.mem_append, List.mem_map]; exact
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨c, hc', he⟩)))))))
  simp only [procConstrained, Program.ctx, mono, heapTy, heapNew, tagTy, refTy,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          BEq.rfl, List.find?_cons_of_pos, constrainedName?, Option.filter, conTyName?,
              List.any_eq_true, beq_iff_eq, List.map_cons, List.map_nil, Prod.mk.injEq,
                  List.cons.injEq, ite_eq_right_iff, reduceCtorEq, imp_false, not_exists, not_and,
                      and_true]
  exact ⟨⟨hHc, fun c h => (hc.1 c h).2⟩, hHc, fun c h => (hc.1 c h).1⟩

/-- The entry store of a call of `Heap.new` on the heap `h` and the tag `t`, with the reference
`r` chosen for its output. -/
private def newEntry (h t r : SemValue) : Store :=
  bind (bind (bind emptyStore (ident "h") h) (ident "t") t) (ident "r") r

/-- The store of a call of `Heap.new` entered with `n` chosen for its output, after the havoc of
its outputs to `h'` and `r`. -/
private def newExit (h t n r h' : SemValue) : Store := bind (bind (newEntry h t n) (ident "h") h')
    (ident "r") r

/-- A name `old ` followed by a name is not one of `h`, `r` and `t`. -/
private theorem mkOld_ne {g : Core.Expression.Ident} {n : String} (hn : n.length < 4) :
    (Core.CoreIdent.mkOld g.name == (⟨n, ()⟩ : Core.Expression.Ident)) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro e
  exact old_ne hn (congrArg Identifier.name e)

/-- The store `Heap.new`'s postconditions read: `old h` the heap at entry, `h` the heap after the
call, `r` the reference and `t` the tag. -/
private theorem newPost_values (Γ : UnorderedProgram) (h t n r h' : SemValue) :
    let P := postStore (entryOld Γ [ident "h", ident "t"] [ident "h", ident "r"] (newEntry h t n))
      (newExit h t n r h')
    P ⟨(Core.CoreIdent.mkOld "h").name, ()⟩ = some h ∧ P ⟨"h", ()⟩ = some h' ∧
      P ⟨"r", ()⟩ = some r ∧ P ⟨"t", ()⟩ = some t := by
  intro P
  have hnone (n : String) (hn : n.length < 4) :
      (Γ.globals.map Prod.fst ++ [ident "h", ident "t"].filter (· ∈ [ident "h", ident "r"])).find?
        (Core.CoreIdent.mkOld ·.name == ⟨n, ()⟩) = none :=
    List.find?_eq_none.mpr fun g _ => by rw [mkOld_ne hn]; exact Bool.false_ne_true
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [P, postStore, entryOld]
    split
    · rename_i g hg
      have hgn := List.find?_some hg
      simp only [beq_iff_eq] at hgn
      have hgh : g = ident "h" := by
        have hgname := (String.append_right_inj _).mp (congrArg Identifier.name hgn)
        cases g; simp_all [ident]
      subst hgh
      simp [newEntry, bind, ident]
    · rename_i hn
      exfalso
      have hnh := List.find?_eq_none.mp hn (ident "h") (by simp [ident])
      exact hnh (beq_self_eq_true _)
  · simp only [P, postStore, entryOld, hnone "h" (by decide)]
    simp [newExit, bind, ident]
  · simp only [P, postStore, entryOld, hnone "r" (by decide)]
    simp [newExit, bind, ident]
  · simp only [P, postStore, entryOld, hnone "t" (by decide)]
    simp [newExit, newEntry, bind, ident]

/-- The erasure in `Γ` keeps the postconditions of `Heap.new` for the program `Γ₀` when it keeps
their types: `Heap`, `Ref`, `Tag`, `bool`, `Locs` and the erased type of each field of `Γ₀`. -/
private theorem eraseExpr_heapNewEnsures {Γ : UnorderedProgram}
    (hH : eraseMono Γ heapTy = heapTy) (hR : eraseMono Γ refTy = refTy)
    (hT : eraseMono Γ tagTy = tagTy) (hB : eraseMono Γ .bool = .bool)
    (hL : eraseMono Γ locsTy = locsTy) :
    ∀ post ∈ heapNewEnsures, eraseExpr Γ post.cond = post.cond := by
  intro post hpost
  have hor : (boolOrFunc (T := Core.CoreLParams)).opExpr =
      .op default ⟨"Bool.Or", default⟩ (some (LMonoTy.arrow .bool (.arrow .bool .bool))) := rfl
  have himp : (boolImpliesFunc (T := Core.CoreLParams)).opExpr =
      .op default ⟨"Bool.Implies", default⟩ (some (LMonoTy.arrow .bool (.arrow .bool .bool))) := rfl
  have hnot : (boolNotFunc (T := Core.CoreLParams)).opExpr =
      .op default ⟨"Bool.Not", default⟩ (some (LMonoTy.arrow .bool .bool)) := rfl
  simp only [heapNewEnsures, List.mem_cons, List.not_mem_nil, or_false] at hpost
  rcases hpost with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [eraseExpr, notT, orT, impliesT, hor, himp, hnot, allocatedT, tagOfT, growsT,
    onlyModifiesT, locsNoneT, apiCall, mkApp, LExpr.replaceUserProvidedType, mkFvar,
    LExpr.noTrigger, eraseMono_arrow, hR, hH, hT, hB, hL]

/-- `bind` updates a bound name. -/
private theorem bind_update {σ : Store} {x : Core.Expression.Ident} {u v : SemValue}
    (hx : σ x = some u) : UpdateState Core.Expression σ x v (bind σ x v) :=
  .update hx (by simp [bind]) fun y hy => by simp [bind, Ne.symm hy]

/-- `bind` initializes an unbound name. -/
private theorem bind_init {σ : Store} {x : Core.Expression.Ident} {v : SemValue}
    (hx : σ x = none) : InitState Core.Expression σ x v (bind σ x v) :=
  .init hx (by simp [bind]) fun y hy => by simp [bind, Ne.symm hy]

/-- A call of `Heap.new` from a store whose `$heap$new` holds the heap `h`, on the tag `tv` of
`c`, into `x`, whose value `u` is a reference safe in the caller's heap component `hp` and
enters as the value of its output, takes its contract: its outputs get the heap `h'` and the
reference `v`, and the heap component becomes `h'`, which is well tagged, grows the caller's heap
component `hp`, is closed and holds the callee's store safely. -/
private theorem newCall_runs {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    {σ : Store} {hp h tv v h₁ h' : SemValue} {ex : Option SemValue} {x : Core.Expression.Ident}
    {c : TypeName} {md : MD} (hh : σ (ident newVar) = some h) {u : SemValue} (hx : σ x = some u)
    (hxn : ident newVar ≠ x)
    (htv : apiEval f [] (tagConst c) = some tv) (hht : IsOfTy f h heapTy)
    (hvt : IsOfTy f v refTy) (hh1t : IsOfTy f h₁ heapTy) (hh't : IsOfTy f h' heapTy)
    (hwt : WellTagged (Program.unordered Γ').ctx f h')
    (hgr : ∀ o, IsOfTy f o refTy →
      apiHolds f [("$h", hp), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) →
      apiHolds f [("$h", h'), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")))
    (hus : SafeRef f hp u) (hss : StoreSafe f h' (newExit h tv u v h₁))
    (hcl : HeapClosed (Program.unordered Γ').ctx f h')
    (hxt : HasVal.valueOfStoredTy (P := Core.Expression) f σ x v) :
    CallProc (Program.unordered Γ').ctx ⟨⟨σ, f⟩, hp, ex⟩ [ident newVar, x] heapNewName
      [mkFvar newVar, tagConst c] md ⟨⟨bind (bind σ (ident newVar) h₁) x v, f⟩, h', ex⟩
      (requiresEvents (Program.unordered Γ').ctx heapNew md f (newEntry h tv u) ++
        checkEvents (Program.unordered Γ').ctx
          (entryChecks (Program.unordered Γ').ctx heapNew) f (heapStore (newEntry h tv u) hp) ++
        assumeEnsuresEvents (Program.unordered Γ').ctx heapNew f (newEntry h tv u)
          (newExit h tv u v h₁)) := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  have hm : eraseMono (Program.unordered Γ').ctx = eraseMono Γ :=
    eraseMono_congr (Γ₁ := (Program.unordered Γ').ctx) (Γ₂ := Γ) hc hk
  have hH := hm ▸ run_eraseMono_heapTy hrun
  have hR := hm ▸ run_eraseMono_refTy hrun
  have hT := hm ▸ run_eraseMono_tagTy hrun
  have hG := callGlobals_heapNew hrun
  have hev : ∀ e : Expr, e = tagConst c → Core.Expression.eval f σ (eraseExpr (Program.unordered
      Γ').ctx e) = some tv := by
    rintro e rfl
    have he : eraseExpr (Program.unordered Γ').ctx (tagConst c) = tagConst c := by
      simp [eraseExpr, tagConst, LExpr.replaceUserProvidedType, hT]
    rw [he]
    exact (LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) _ fun y ty hy => by
      simp [tagConst, LExpr.freeVars] at hy).trans htv
  have hfp : (Program.unordered Γ').ctx.findProcedure? heapNewName = some heapNew :=
    run_findProcedure_heapNew (Γ := Γ) (Γ' := Γ') hrun
  have htvt : IsOfTy f tv tagTy := by
    obtain ⟨-, τ, hτ, -, rfl⟩ := (LExpr.denoteEval_eq_some_iff (T := Core.CoreLParams)).mp htv
    cases hτ
    exact ⟨rfl, by simp [LTy.toMonoType?, LExpr.denoteEvalResult,
      ground_toMonoTy (τ := tagTy) rfl]⟩
  refine .abstract (outs := [h₁, v]) (σL := bind (bind σ (ident newVar) h₁) x v) hfp rfl ?frame
      ?safe ?havoc hh't hwt hgr hss hcl
    (by simp [hxn]) ?read (.cons ⟨h, _, hh, hht, hh1t⟩ (.cons hxt .nil)) ?upd ?back
  case frame =>
    obtain ⟨prev, ty, hp', hpt, -⟩ := hxt
    rw [hx] at hp'
    cases hp'
    refine ⟨[], [h, tv], [u], emptyStore, bind (bind emptyStore (ident "h") h) (ident "t") tv,
      by rw [hG]; exact .read_none, by rw [hG]; exact .init_none, ?_, ?_, ?_, ?_⟩
    · refine .eval_some (fun y hy => ?_) ?_ (.eval_some (fun y hy => ?_) (hev _ rfl) .eval_none)
      · simp only [HasFvars.getFvars, eraseExpr, mkFvar, LExpr.replaceUserProvidedType,
          Option.map_none, LExpr.LExpr.getVars, List.mem_cons, List.not_mem_nil, or_false] at hy
        subst hy; show (σ (ident newVar)).isSome = true; rw [hh]; rfl
      · exact LExpr.denoteEval_fvar hh hht.1
      · simp [eraseExpr, tagConst, LExpr.replaceUserProvidedType, HasFvars.getFvars,
          LExpr.LExpr.getVars] at hy
    · exact .init_some (bind_init rfl) (.init_some (bind_init (by simp [bind, ident, emptyStore]))
        .init_none)
    · rw [show outOnlyLhs heapNew [ident newVar, x] = [x] by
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
      ⟨h, mono heapTy, by simp [newEntry, bind, ident], hht, hh1t⟩
      (.update_some (bind_update (u := u) (by simp [bind, ident, newEntry]))
        ⟨u, ty, by simp [bind, ident, newEntry], hpt, hvt'⟩ .update_none)
  case read =>
    exact .read_some (by simp [newExit, bind, ident]) hh1t.1
      (.read_some (by simp [newExit, bind, ident]) hvt.1 .read_none)
  case upd =>
    exact .update_some (bind_update hh)
      (.update_some (bind_update (u := u) (by simp [bind, Ne.symm hxn, hx])) .update_none)
  case back =>
    exact ⟨[], by rw [hG]; exact .read_none, by rw [hG]; exact .update_none⟩

/-- Closedness reads only the composites and the constrained types. -/
theorem heapClosed_congr {Γ₁ Γ₂ : UnorderedProgram} (hc : Γ₁.composites = Γ₂.composites)
    (hk : Γ₁.constrained = Γ₂.constrained) (he : elemTys Γ₁ = elemTys Γ₂) {f : Fac} {h : SemValue}
    (hcl : HeapClosed Γ₁ f h) : HeapClosed Γ₂ f h := by
  have hf : Γ₁.findField? = Γ₂.findField? := by
    funext r; simp only [UnorderedProgram.findField?, UnorderedProgram.findComposite?, hc]
  have hfm : fieldMonoTy Γ₁ = fieldMonoTy Γ₂ := by
    funext d; simp only [fieldMonoTy, eraseMono_congr hc hk]
  unfold HeapClosed at hcl ⊢
  rw [← hf, ← hfm, ← he]
  exact hcl

/-- The checks after a call of `Heap.new` are assertions. -/
private theorem callPostChecks_heapNew {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    (vars : List (String × String)) (lhs : List Core.Expression.Ident) (md : MD) (hl : lhs.length =
        2) :
    ∀ c ∈ callPostChecks (Program.unordered Γ').ctx vars lhs heapNewName md,
      ∃ l e m, c = .assert l e m := by
  have hpost : ∀ c ∈ ((procConstrained (Program.unordered Γ').ctx heapNewName).2.zip lhs).flatMap
      (fun (tx : Option String × Core.Expression.Ident) =>
        (match tx.1 with
          | some t => checkOf (Program.unordered Γ').ctx false t (mkFvar tx.2.name) md
          | none => []) ++
        (if vars.lookup tx.2.name == tx.1 then [] else
          checkVar (Program.unordered Γ').ctx vars true tx.2 md)), ∃ l e m, c = .assert l e m := by
    rw [procConstrained_heapNew hrun]
    match lhs, hl with
    | [a, b], _ =>
      intro c hc
      simp only [List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons, List.flatMap_nil,
        List.nil_append, List.append_nil, List.mem_append] at hc
      rcases hc with hc | hc <;> split at hc <;>
        first | cases hc | exact checkVar_assert c hc
  intro c hc
  unfold callPostChecks at hc
  split at hc
  · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    obtain ⟨l, e, m, rfl⟩ := hpost c' hc'
    exact ⟨_, _, _, rfl⟩
  · exact hpost c hc

/-- A call of `Heap.new` checks no constraint of its inputs. -/
private theorem entryChecks_heapNew {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    entryChecks (Program.unordered Γ').ctx heapNew = [] := by
  have hp := procConstrained_heapNew hrun
  have hf : ((Program.unordered Γ').ctx.procedures.reverse.find? (·.name == heapNewName)) =
      some heapNew := by
    obtain ⟨_, -, rfl⟩ := run_ok hrun
    simp [Program.ctx, List.reverse_append, heapNew]
  simp only [procConstrained, hf, heapNew, List.map_cons, List.map_nil, Prod.mk.injEq,
    List.cons.injEq, and_true] at hp
  obtain ⟨⟨h1, h2⟩, -, h3⟩ := hp
  simp [entryChecks, constrainedVars, addConstrainedVar, heapNew, h1, h2, h3, checkVar]

/-- The assumptions of postconditions that hold, after a call that takes a contract, are
inserted assumptions. -/
theorem assumes_htrace {Γ : UnorderedProgram} {f : Fac} {p : Procedure} {σ₀ σ₁ : Store}
    (h : ∀ q ∈ p.ensures, Core.Expression.eval f
      (postStore (entryOld Γ (p.inputs.map Prod.fst) (p.outputs.map Prod.fst) σ₀) σ₁)
      (eraseExpr Γ q.cond) = some (HasBool.ttVal (P := Core.Expression) f)) :
    HTrace [] (assumeEnsuresEvents Γ p f σ₀ σ₁) := by
  unfold assumeEnsuresEvents postEvents
  generalize p.ensures = es at h ⊢
  induction es with
  | nil => exact .nil
  | cons q qs ih =>
    exact .assume (h q (.head _)) (ih fun q' hq => h q' (.tail _ hq))

/-- The assumptions of `Heap.new`'s postconditions after a call that takes an allocation hold. -/
private theorem newEnsures_htrace {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hm : HeapApiModel (Program.unordered Γ).ctx f) {h tv u v h' : SemValue} {c : TypeName}
    (hn : NewObj f h c u v h') (htv : apiEval f [] (tagConst c) = some tv) (n : SemValue) :
    HTrace [] (assumeEnsuresEvents (Program.unordered Γ').ctx heapNew f (newEntry h tv n)
      (newExit h tv n v h')) := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  have hm' : eraseMono (Program.unordered Γ').ctx = eraseMono Γ :=
    eraseMono_congr (Γ₁ := (Program.unordered Γ').ctx) (Γ₂ := Γ) hc hk
  have he := eraseExpr_heapNewEnsures (Γ := (Program.unordered Γ').ctx)
    (hm' ▸ run_eraseMono_heapTy hrun) (hm' ▸ run_eraseMono_refTy hrun)
    (hm' ▸ run_eraseMono_tagTy hrun) (hm' ▸ run_eraseMono_bool hrun)
    (hm' ▸ run_eraseMono_locsTy hrun)
  obtain ⟨h0, h1, hr, ht⟩ := newPost_values (Program.unordered Γ').ctx h tv n v h'
  have hold := heapNewEnsures_hold hm h0 h1 hr ht hn htv
  exact assumes_htrace fun p hp => by rw [he p hp]; exact hold p hp

/-- A test between two classes is their subtyping. -/
private theorem isSubtypeTy_tcon (p : UnorderedProgram) (a b : TypeName) :
    p.isSubtypeTy (tcon a) (tcon b) = p.isSubtype a b := by
  unfold UnorderedProgram.isSubtypeTy
  generalize arrayDepth _ + _ = n
  cases n <;> simp [UnorderedProgram.isSubtypeTy.go, tcon]

/-- The fields of a new object of a class are the same in the part of a program the relation
reads. -/
private theorem newFields_ctx (Γ : UnorderedProgram) (c : TypeName) :
    newFields (Program.unordered Γ).ctx c = newFields Γ c := by
  unfold newFields
  congr 1
  funext rd
  obtain ⟨r, _⟩ := rd
  simp only [isSubtypeTy_tcon, isSubtype_congr (p := (Program.unordered Γ).ctx) (q := Γ) rfl]

/-- The fields a `new` lists are the same in the part of a program the relation reads. -/
private theorem listedFields_ctx (Γ : UnorderedProgram) (c : TypeName)
    (inits : List (FieldRef × Expr)) :
    listedFields (Program.unordered Γ).ctx c inits = listedFields Γ c inits := by
  simp only [listedFields, newFields_ctx]

/-- The writes of a `new` in the part of a program the relation reads are its writes in the
program. -/
private theorem newWrites_ctx {Γ : UnorderedProgram} {f : Fac} {σ : Store} {h o : SemValue}
    {inits : List (FieldRef × Expr)} :
    ∀ {fs : List (FieldRef × FieldDecl)} {h₁ h' : SemValue},
      NewWrites (Program.unordered Γ).ctx f σ h o inits fs h₁ h' →
        NewWrites Γ f σ h o inits fs h₁ h'
  | [], _, _, hw => hw
  | (_, _) :: _, _, _, ⟨e, w, h₂, hd, hie, hce, hsw, hwt, hwr, hrest⟩ => by
    have hm : eraseMono (Program.unordered Γ).ctx = eraseMono Γ := eraseMono_congr rfl rfl
    have hfm : fieldMonoTy (Program.unordered Γ).ctx = fieldMonoTy Γ := by
      funext d; simp only [fieldMonoTy, hm]
    refine ⟨e, w, h₂, hd, ?_, ?_, hsw, hfm ▸ hwt, hfm ▸ hwr, newWrites_ctx hrest⟩
    · exact hie
    · have hce' : ceval (Program.unordered Γ).ctx = ceval Γ := by
        funext f σ e; unfold ceval eraseExpr; rw [hm]
      exact hce' ▸ hce

/-- The writes of a `new` keep the heap a heap, and allocate in the heap after them exactly the
references allocated in the heap before them. -/
private theorem newWrites_alloc {Γ : UnorderedProgram} {f : Fac} (hm : HeapApiModel Γ f)
    {σ : Store} {h o : SemValue} {inits : List (FieldRef × Expr)} (ho : IsOfTy f o refTy) :
    ∀ {fs : List (FieldRef × FieldDecl)} {h₁ h' : SemValue}, IsOfTy f h₁ heapTy →
      NewWrites Γ f σ h o inits fs h₁ h' → IsOfTy f h' heapTy ∧ ∀ p, IsOfTy f p refTy →
        (apiHolds f [("$h", h'), ("$o", p)] (allocatedT (apiVar "$h") (apiVar "$o")) ↔
          apiHolds f [("$h", h₁), ("$o", p)] (allocatedT (apiVar "$h") (apiVar "$o")))
  | [], _, _, hh, hw => by cases hw; exact ⟨hh, fun _ _ => .rfl⟩
  | (r, d) :: _, h₁, _, hh, ⟨_, w, h₂, hd, _, _, _, hw, hwr, hrest⟩ => by
    obtain ⟨hh', hiff⟩ := newWrites_alloc hm ho (write_isHeap hwr) hrest
    refine ⟨hh', fun p hp => (hiff p hp).trans ?_⟩
    simp only [apiHolds]
    rw [hm.writeKeepsAllocated r d (findField?_mem hd) h₁ o w h₂ p hh ho hw hp hwr]

/-- The lowered writes of a `new` (`writeCmds`), with their checks, run from a store whose
`$heap` holds the heap `h₁` after the allocation and whose `$heap$obj` holds the new reference
`o`, when each initializer evaluates there to the value the input's write takes and names no
variable with the prefix `$heap`. They reach a store that differs only at `$heap`, which holds
the heap after the writes; their events are assertions. -/
private theorem writes_run {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEvalVar (P := Core.Expression) f) (vars' : List (String × String))
    {σ : Store} {h o hp : SemValue} {ex : Option SemValue}
    {inits : List (FieldRef × Expr)} {md : MD} (ho : IsOfTy f o refTy) :
    ∀ {fs : List (FieldRef × FieldDecl)} {wss : List (List IRCmd)} {h₁ h' : SemValue}
      {σ' : Store}, NewWrites Γ f σ h o inits fs h₁ h' →
      List.Rel₂ (fun (rd : FieldRef × FieldDecl) ws => ∃ e, inits.lookup rd.1 = some e ∧
        ws = writeCmds Γ rd.1 rd.2 e md) fs wss →
      (∀ rd ∈ fs, ∀ e, inits.lookup rd.1 = some e → ExprOffHeap (eraseExpr Γ e) ∧
        ∀ w, ceval Γ f σ e = some w → Core.Expression.eval f σ' (eraseExpr Γ e) = some w) →
      σ' (ident heapVar) = some h₁ → σ' (ident objVar) = some o → IsOfTy f h₁ heapTy →
      ∃ σ'' evs, RunsNormally (Program.unordered Γ').ctx ⟨⟨σ', f⟩, hp, ex⟩
          (wss.flatten.flatMap (checkedCmd (Program.unordered Γ').ctx vars')) ⟨⟨σ'', f⟩, hp, ex⟩
          evs ∧ HTrace [] evs ∧ σ'' (ident heapVar) = some h' ∧
        ∀ y, y ≠ ident heapVar → σ'' y = σ' y
  | [], _, _, _, σ', hw, .nil, _, hh, _, _ => by
    cases hw
    exact ⟨σ', [], .nil, .nil, hh, fun _ _ => rfl⟩
  | (r, d) :: fs, _ :: wss, h₁, h', σ', ⟨e, w, h₂, hd, hie, hce, _, hwt, hwr, hrest⟩,
      .cons ⟨e', hie', rfl⟩ hr, hev, hh, hob, hht => by
    have hee : e' = e := Option.some.inj (hie'.symm.trans hie)
    subst e'
    obtain ⟨heo, hev₁⟩ := hev (r, d) (.head _) e hie
    have hE := hev₁ w hce
    obtain ⟨hc, hk⟩ := run_keeps hrun
    have hm' : eraseMono (Program.unordered Γ').ctx = eraseMono Γ :=
      eraseMono_congr (Γ₁ := (Program.unordered Γ').ctx) (Γ₂ := Γ) hc hk
    have hx' : eraseExpr (Program.unordered Γ').ctx = eraseExpr Γ := by
      funext e; unfold eraseExpr; rw [hm']
    have hwT := eraseExpr_writeT (Γ := (Program.unordered Γ').ctx) (r := r) (a := heapVar)
      (b := objVar) (e := e) (hm' ▸ run_eraseMono_heapTy hrun) (hm' ▸ run_eraseMono_refTy hrun)
      (hm' ▸ run_eraseMono_field hrun hd)
    have hh₂ := write_isHeap hwr
    have hset : EvalCmdE Core.Expression f σ'
        (.set (ident heapVar) (.det (eraseExpr (Program.unordered Γ').ctx
          (writeT (fieldMonoTy Γ d) (mkFvar heapVar) (mkFvar objVar)
            (fieldConst r (fieldMonoTy Γ d)) e))) md) (bind σ' (ident heapVar) h₂) [] := by
      rw [hwT, hx']
      exact set_runs hwf ((eval_writeT_api hht ho hwt (LExpr.denoteEval_fvar hh hht.1)
        (LExpr.denoteEval_fvar hob ho.1) hE).trans hwr) hh hht hh₂
    obtain ⟨ev₁, r₁, t₁⟩ := asserts_checked_run (Program.unordered Γ').ctx ⟨σ', f⟩ hp ex vars' _
      checkOf_assert
    obtain ⟨ev₂, r₂, t₂⟩ := set_checked_runs (Γ := (Program.unordered Γ').ctx) (ρ := ⟨σ', f⟩)
      (hp := hp) (ex := ex) (vars := vars') hset
      (bind_safe (safeRef_of_isOfTy hh₂ (by decide) (by decide) (by decide)))
    have hoff : ∀ y, y ≠ ident heapVar → bind σ' (ident heapVar) h₂ y = σ' y := fun y hy => by
      simp [bind, hy]
    obtain ⟨σ'', ev₃, r₃, t₃, hh'', hk''⟩ := writes_run hrun hwf vars' (ex := ex) ho hrest hr
      (fun rd hrd e he => ⟨(hev rd (.tail _ hrd) e he).1, fun w hw => by
        rw [eval_offHeap (hev rd (.tail _ hrd) e he).1 fun y hy => hoff y (ne_heapVar hy)]
        exact (hev rd (.tail _ hrd) e he).2 w hw⟩)
      (by simp [bind]) (by rw [hoff _ objVar_ne_heapVar]; exact hob) hh₂
    refine ⟨σ'', ev₁ ++ ev₂ ++ ev₃, ?_, ?_, hh'', fun y hy => (hk'' y hy).trans (hoff y hy)⟩
    · have hl : (writeCmds Γ r d e md ++ wss.flatten).flatMap
          (checkedCmd (Program.unordered Γ').ctx vars') =
          ((checkOf Γ true (mangle (fieldDeclTy d)) e md).map IRCmd.cmd).flatMap
            (checkedCmd (Program.unordered Γ').ctx vars') ++
          checkedCmd (Program.unordered Γ').ctx vars'
            (.cmd (.set (ident heapVar) (.det (writeT (fieldMonoTy Γ d) (mkFvar heapVar)
              (mkFvar objVar) (fieldConst r (fieldMonoTy Γ d)) e)) md)) ++
          wss.flatten.flatMap (checkedCmd (Program.unordered Γ').ctx vars') := by
        simp [writeCmds, setTo, List.flatMap_append]
      rw [List.flatten_cons, hl]
      exact (r₁.append r₂).append r₃
    · simpa [List.flatMap_append] using (t₁.append t₂).append t₃

/-- An allocation of the input is simulated by its lowering, each lowered command with its
checks for the output's constrained variables `vars'`. The lowering runs from a state related
to the input's, whose temporaries `ts` have the prefix `$heap` and include `$heap$new` and
`$heap$obj` and whose heap is closed, in a factory that is a lawful model of the heap API, and
reaches a state related to the input's after the allocation and the writes of the new object's
fields. The variable the `new` writes holds a reference, and its initializers read neither it
nor a name with the prefix `$heap`, so that they have, after the allocation, the values the
input's writes take before it. Its events are the input's with assertions and true assumptions
inserted: the assumptions are `Heap.new`'s postconditions, which hold of the heap and the
reference of the input's allocation. The relation runs both programs as the part it reads
(`Program.ctx`). -/
theorem new_simulates {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    (vars' : List (String × String)) {ts : List (String × LMonoTy)} (hnt : (newVar, heapTy) ∈ ts)
    (hot : (objVar, refTy) ∈ ts) (hpfx : ∀ p ∈ ts, pfx.isPrefixOf p.1)
    {x : Core.Expression.Ident} {c : TypeName} {inits : List (FieldRef × Expr)} {md : MD}
    {s s₁ s' : CState} {evs : Trace Core.Expression} {rv : List String} {cs : List IRCmd}
    (h : EvalIRCmd (Program.unordered Γ).ctx s (.new x c inits md) s₁ evs)
    (hcs : lowerCmd Γ rv (.new x c inits md) = .ok cs)
    (hx : ¬ pfx.isPrefixOf x.name)
    (hinit : ∀ rd ∈ newFields Γ c, ∀ e, inits.lookup rd.1 = some e →
      ∀ y ty, (y, ty) ∈ (eraseExpr Γ e).freeVars → ¬ pfx.isPrefixOf y.name ∧ y ≠ x)
    (hxr : ∀ u, s.env.store x = some u → IsOfTy s.env.factory u refTy)
    (hwf : WellFormedSemanticEval (P := Core.Expression) s.env.factory)
    (hha : HeapApiModel (Program.unordered Γ).ctx s.env.factory)
    (hcl : HeapClosed (Program.unordered Γ).ctx s.env.factory s.heap)
    (hsafe : StoreSafeComposite s.env.factory s.heap s.env.store)
    (hs : StateRel Γ ts s s') :
    ∃ s₁' evs', RunsNormally (Program.unordered Γ').ctx s'
        (cs.flatMap (checkedCmd (Program.unordered Γ').ctx vars')) s₁' evs' ∧
      HTrace evs evs' ∧ StateRel Γ ts s₁ s₁' := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  obtain ⟨⟨σ', f'⟩, hp, e'⟩ := s'
  obtain rfl : f' = s.env.factory := hs.factory
  obtain rfl : e' = s.exn := hs.exn
  obtain ⟨wss, hwss, rfl⟩ := lowerCmd_new hcs
  cases h with
  | @new _ _ _ _ _ cd v r h₁ h' σin hcd hn hnw hxs hu =>
  cases hu with
  | update hold hsome hrest =>
  rename_i uₓ
  have hvr : IsOfTy s.env.factory v refTy := by
    obtain ⟨prev, ty, hp', h1, h2⟩ := hxs
    cases hp'.symm.trans hold
    exact ⟨h2.1, (hxr _ hold).2.trans (h1.2.symm.trans h2.2)⟩
  have hrv := refOf_ref hn.1 hvr
  subst hrv
  have hnw' : NewWrites Γ s.env.factory s.env.store s.heap r inits (listedFields Γ c inits) h₁ h' :=
    listedFields_ctx Γ c inits ▸ newWrites_ctx hnw
  have hn' := hn
  obtain ⟨-, hfresh, halloc, htag, hexact, -, -⟩ := hn'
  obtain ⟨hh0, -⟩ := allocated_typed hfresh
  obtain ⟨hh1t, hvt⟩ := allocated_typed halloc
  obtain ⟨hh't, hiff⟩ := newWrites_alloc hha hvt hh1t hnw
  obtain ⟨tv, htvt, htve⟩ := apiEval_op (f := s.env.factory) (n := s!"{c}$Tag") (ty := tagTy) rfl
  have htv : apiEval s.env.factory [] (tagConst c) = some tv := htve []
  have hg₁ : AllocGrows s.env.factory s.heap h₁ := allocGrows_newObj hha hn
  have hg : AllocGrows s.env.factory s.heap h' := fun o ho ha => (hiff o ho).2 (hg₁ o ho ha)
  have hH := run_eraseMono_heapTy hrun
  have hnh : ident newVar ≠ ident heapVar := fun h => by
    have hname := congrArg (fun x : Core.Expression.Ident => x.name) h
    simp only [ident, newVar, heapVar, readHeapVar, pfx] at hname
    exact absurd hname (by decide)
  have hon : ident objVar ≠ ident newVar := fun h => by
    have hname := congrArg (fun x : Core.Expression.Ident => x.name) h
    simp only [ident, newVar, objVar, readObjVar, pfx] at hname
    exact absurd hname (by decide)
  have hxn : ident newVar ≠ x := (ne_newVar hx).symm
  have hxh : x ≠ ident heapVar := ne_heapVar hx
  have hxo : x ≠ ident objVar := ne_objVar hx
  -- the first assignment, `$heap$new := $heap`
  obtain ⟨u0, hu0, hu0t⟩ := hs.temps (newVar, heapTy) hnt
  rw [hH] at hu0t
  let σ₁ := bind σ' (ident newVar) s.heap
  have hE1 : EvalCmdE Core.Expression s.env.factory σ'
      (.set (ident newVar) (.det (eraseExpr (Program.unordered Γ').ctx (mkFvar heapVar))) md) σ₁ []
          :=
    set_runs hwf.var (by
      simp only [eraseExpr, mkFvar, LExpr.replaceUserProvidedType]
      exact LExpr.denoteEval_fvar hs.heap hh0.1) hu0 hu0t hh0
  obtain ⟨ev₁, r₁, t₁⟩ := set_checked_runs (Γ := (Program.unordered Γ').ctx)
    (ρ := ⟨σ', s.env.factory⟩) (hp := hp) (ex := s.exn) (vars := vars') (e := mkFvar heapVar) hE1
    (bind_safe (safeRef_of_isOfTy hh0 (by decide) (by decide) (by decide)))
  -- the call of `Heap.new`
  have hwt : WellTagged (Program.unordered Γ').ctx s.env.factory h' := by
    rw [wellTagged_lowered hrun]
    exact fun o ho ha => wellTagged_newObj hcd hs.wellTagged hn o ho ((hiff o ho).1 ha)
  have hus : SafeRef s.env.factory hp uₓ :=
    ((hsafe x uₓ hold).ref (hxr _ hold)).mono fun o ho ha => (hs.outAlloc o ho).mpr ha
  have hss : StoreSafe s.env.factory h' (newExit s.heap tv uₓ r h₁) := by
    intro y w hy
    simp only [newExit, newEntry, bind] at hy
    repeat' split at hy
    all_goals first
      | (cases hy; exact safeRef_of_ref hvt (.inr ((hiff _ hvt).2 halloc)))
      | (cases hy; exact safeRef_of_isOfTy hh1t (by decide) (by decide) (by decide))
      | (cases hy; exact safeRef_of_isOfTy htvt (by decide) (by decide) (by decide))
      | (cases hy; exact safeRef_of_isOfTy hh0 (by decide) (by decide) (by decide))
      | (cases hy; exact ((hsafe x _ hold).ref (hxr _ hold)).mono hg)
      | cases hy
  have hcl' : HeapClosed (Program.unordered Γ').ctx s.env.factory h' :=
    heapClosed_congr (Γ₁ := (Program.unordered Γ).ctx) (Γ₂ := (Program.unordered Γ').ctx) hc.symm
      hk.symm (run_elemTys hrun).symm
      (newWrites_safe hha hvt hh1t hg₁ (heapClosed_newObj hha hn hcl) hnw).1
  let σ₂ := bind (bind σ₁ (ident newVar) h₁) x r
  have hcall := newCall_runs (md := md) hrun (σ := σ₁) (hp := hp) (ex := s.exn) (h' := h')
    (by simp [σ₁, bind])
    (u := uₓ) (by simp only [σ₁, bind, Ne.symm hxn, ↓reduceIte]; exact (hs.offHeap x hx).trans hold)
        hxn htv hh0 hvt hh1t hh't hwt
    (fun o ho ha => hg o ho ((hs.outAlloc o ho).mp ha)) hus hss hcl' (by
      obtain ⟨w, ty, hw, hwt, hvt'⟩ := hxs
      refine ⟨w, ty, ?_, hwt, hvt'⟩
      simp only [σ₁, bind, Ne.symm hxn, ↓reduceIte]
      exact (hs.offHeap x hx).trans hw)
  obtain ⟨ev₂, r₂, t₂⟩ := asserts_run (Program.unordered Γ').ctx ⟨σ₂, s.env.factory⟩ h' s.exn _
    (callPostChecks_heapNew hrun vars' [ident newVar, x] md rfl)
  -- the assignment `$heap := $heap$new`
  let σ₃ := bind σ₂ (ident heapVar) h₁
  have hσ₂n : σ₂ (ident newVar) = some h₁ := by simp [σ₂, bind, hxn]
  have hσ₂h : σ₂ (ident heapVar) = some s.heap := by
    simp only [bind, Ne.symm hxh, ↓reduceIte, hnh.symm, σ₂, σ₁]
    exact hs.heap
  have hE3 : EvalCmdE Core.Expression s.env.factory σ₂
      (.set (ident heapVar) (.det (eraseExpr (Program.unordered Γ').ctx (mkFvar newVar))) md)
      σ₃ [] :=
    set_runs hwf.var (by
      simp only [eraseExpr, mkFvar, LExpr.replaceUserProvidedType]
      exact LExpr.denoteEval_fvar hσ₂n hh1t.1) hσ₂h hh0 hh1t
  obtain ⟨ev₃, r₃, t₃⟩ := set_checked_runs (Γ := (Program.unordered Γ').ctx)
    (ρ := ⟨σ₂, s.env.factory⟩) (hp := h') (ex := s.exn) (vars := vars') (e := mkFvar newVar) hE3
    (bind_safe (safeRef_of_isOfTy hh1t (by decide) (by decide) (by decide)))
  have hpre : callPreChecks (Program.unordered Γ').ctx heapNewName [mkFvar newVar, tagConst c] md =
      [] := by
    simp [callPreChecks, procConstrained_heapNew hrun]
  have r₂' := RunsNormally.cons (EvalIRCmd.call hcall) rfl r₂
  -- the store `σ₃` agrees with the input's after the allocation off the heap's names
  have hσ₃ : ∀ y : Core.Expression.Ident, ¬ pfx.isPrefixOf y.name → σ₃ y = σin y := by
    intro y hy
    have hyx : y ≠ ident heapVar := ne_heapVar hy
    have hyn : y ≠ ident newVar := ne_newVar hy
    simp only [σ₃, σ₂, σ₁, bind, hyx, ↓reduceIte]
    by_cases hyx' : y = x
    · subst hyx'; simp [hsome]
    · simp only [hyx', hyn, ↓reduceIte]
      exact (hs.offHeap y hy).trans (hrest y (Ne.symm hyx')).symm
  -- the copy of the reference to `$heap$obj`, then the writes of the fields
  obtain ⟨σF, ev₄, r₄, t₄, hFh, hFo, hFk⟩ : ∃ σF evs, RunsNormally (Program.unordered Γ').ctx
      ⟨⟨σ₃, s.env.factory⟩, h', s.exn⟩
      ((setTo objVar (mkFvar x.name) md :: wss.flatten).flatMap
        (checkedCmd (Program.unordered Γ').ctx vars')) ⟨⟨σF, s.env.factory⟩, h', s.exn⟩ evs ∧
      HTrace [] evs ∧ σF (ident heapVar) = some h' ∧
      (∃ u, σF (ident objVar) = some u ∧ IsOfTy s.env.factory u refTy) ∧
      ∀ y, y ≠ ident heapVar → y ≠ ident objVar → σF y = σ₃ y := by
    have hσ₃o : σ₃ (ident objVar) = σ' (ident objVar) := by
      simp only [σ₃, σ₂, σ₁, bind, hon, Ne.symm hxo, ↓reduceIte]
      split
      · exact absurd ‹_› objVar_ne_heapVar
      · rfl
    obtain ⟨u₀, hu₀, hu₀t⟩ := hs.temps (objVar, refTy) hot
    rw [run_eraseMono_refTy hrun] at hu₀t
    have hσ₃x : σ₃ (ident x.name) = some r := by
      rw [show ident x.name = x from rfl]
      simp [σ₃, σ₂, bind, hxh]
    let σ₄ := bind σ₃ (ident objVar) r
    have hE4 : EvalCmdE Core.Expression s.env.factory σ₃
        (.set (ident objVar) (.det (eraseExpr (Program.unordered Γ').ctx (mkFvar x.name))) md)
        σ₄ [] :=
      set_runs hwf.var (by
        simp only [eraseExpr, mkFvar, LExpr.replaceUserProvidedType]
        exact LExpr.denoteEval_fvar hσ₃x hvt.1) (hσ₃o.trans hu₀) hu₀t hvt
    obtain ⟨ev₅, r₅, t₅⟩ := set_checked_runs (Γ := (Program.unordered Γ').ctx)
      (ρ := ⟨σ₃, s.env.factory⟩) (hp := h') (ex := s.exn) (vars := vars') (e := mkFvar x.name) hE4
      (bind_safe (safeRef_of_ref hvt (.inr ((hiff _ hvt).2 halloc))))
    have hσ₄ : ∀ y, y ≠ ident objVar → σ₄ y = σ₃ y := fun y hy => by simp [σ₄, bind, hy]
    obtain ⟨σF, ev₆, r₆, t₆, hFh, hFk⟩ := writes_run hrun hwf.var vars' (hp := h') (ex := s.exn)
      (md := md)
      (σ' := σ₄) hvt hnw' hwss
      (fun rd' hrd e he => by
        have hfv := hinit rd' (List.mem_filter.mp hrd).1 e he
        refine ⟨fun y ty hy => (hfv y ty hy).1, fun w hw => ?_⟩
        rw [← hw]
        exact LExpr.denoteEval_congr (T := Core.CoreLParams) (M := s.env.factory) _
          fun y ty hy => by
            obtain ⟨hyp, hyx⟩ := hfv y ty hy
            rw [hσ₄ y (ne_objVar hyp), hσ₃ y hyp]
            exact hrest y (Ne.symm hyx))
      (by rw [hσ₄ _ objVar_ne_heapVar.symm]; simp [σ₃, bind]) (by simp [σ₄, bind]) hh1t
    refine ⟨σF, ev₅ ++ ev₆, ?_, by simpa [List.flatMap_append] using t₅.append t₆, hFh,
      ⟨r, by rw [hFk _ objVar_ne_heapVar]; simp [σ₄, bind], hvt⟩,
      fun y hyh hyo => (hFk y hyh).trans (hσ₄ y hyo)⟩
    rw [List.flatMap_cons]
    exact r₅.append r₆
  have hlist : ([setTo newVar (mkFvar heapVar) md,
      IRCmd.call [ident newVar, x] heapNewName [mkFvar newVar, tagConst c] md,
      setTo heapVar (mkFvar newVar) md, setTo objVar (mkFvar x.name) md] ++ wss.flatten).flatMap
        (checkedCmd (Program.unordered Γ').ctx vars') =
      checkedCmd (Program.unordered Γ').ctx vars' (setTo newVar (mkFvar heapVar) md) ++
        ((IRCmd.call [ident newVar, x] heapNewName [mkFvar newVar, tagConst c] md ::
          (callPostChecks (Program.unordered Γ').ctx vars' [ident newVar, x] heapNewName md).map
            .cmd) ++
          checkedCmd (Program.unordered Γ').ctx vars' (setTo heapVar (mkFvar newVar) md)) ++
        (setTo objVar (mkFvar x.name) md :: wss.flatten).flatMap
          (checkedCmd (Program.unordered Γ').ctx vars') := by
    simp [checkedCmd, hpre]
  refine ⟨⟨⟨σF, s.env.factory⟩, h', s.exn⟩, _, hlist ▸ (r₁.append (r₂'.append r₃)).append r₄,
    ?trace, ?rel⟩
  case trace =>
    have hreq : requiresEvents (Program.unordered Γ').ctx heapNew md s.env.factory
        (newEntry s.heap tv uₓ) = [] := rfl
    have hchk : checkEvents (Program.unordered Γ').ctx
        (entryChecks (Program.unordered Γ').ctx heapNew)
        s.env.factory (heapStore (newEntry s.heap tv uₓ) hp) = [] := by
          rw [entryChecks_heapNew hrun]; rfl
    have te := newEnsures_htrace hrun hha hn htv uₓ
    have hall := (t₁.append (te.append (t₂.append t₃))).append t₄
    simpa [hreq, hchk, List.flatMap_append] using hall
  case rel =>
    refine ⟨rfl, fun y hy => ?_, hFh, fun p hp' => ?_, rfl, ⟨hh't, ?_⟩, fun _ _ => .rfl⟩
    · show σF y = σin y
      rw [hFk y (ne_heapVar hy) (ne_objVar hy)]
      exact hσ₃ y hy
    · show ∃ u, σF (ident p.1) = some u ∧ IsOfTy s.env.factory u (eraseMono Γ p.2)
      obtain ⟨u, hu, hut⟩ := hs.temps p hp'
      have hpx : ident p.1 ≠ x := fun e => hx (by rw [← e]; exact hpfx p hp')
      by_cases hph : ident p.1 = ident heapVar
      · have hu' : u = s.heap := Option.some.inj (hu.symm.trans (hph ▸ hs.heap))
        subst hu'
        refine ⟨h', hph ▸ hFh, ?_⟩
        rw [isOfTy_unique hut hh0]; exact hh't
      · by_cases hpo : ident p.1 = ident objVar
        · obtain ⟨u', hu', hu't⟩ := hFo
          refine ⟨u', hpo ▸ hu', ?_⟩
          obtain ⟨u₀, hu₀, hu₀t⟩ := hs.temps (objVar, refTy) hot
          have := Option.some.inj (hu.symm.trans (hpo ▸ hu₀))
          subst this
          rw [isOfTy_unique hut hu₀t, run_eraseMono_refTy hrun]; exact hu't
        · rw [hFk _ hph hpo]
          by_cases hpn : ident p.1 = ident newVar
          · have hu' : u = u0 := Option.some.inj (hu.symm.trans (hpn ▸ hu0))
            subst hu'
            refine ⟨h₁, by simp [σ₃, σ₂, bind, hpn, hnh, hxn], ?_⟩
            rw [isOfTy_unique hut hu0t]; exact hh1t
          · exact ⟨u, by simp only [bind, hph, ↓reduceIte, hpx, hpn, σ₃, σ₂, σ₁]; exact hu, hut⟩
    · intro o ho ha
      refine (hwt o ho ha).imp (fun ⟨c', hc', ht⟩ => ⟨c', ?_, ht⟩) id
      rwa [show (Program.unordered Γ').ctx.composites = Γ.composites from hc] at hc'

end -- public section

end Cortex.HeapExplicit
