/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitSim
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicit
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitProps
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitSim
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryWF
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.Denote.LExprDenoteCompute

set_option allowUnsafeReducibility true

attribute [local semireducible] Lambda.LExpr.typeCheck

/-! # The lowered allocation simulates the input's

An allocation `x := new C(…)` of the input is lowered to a call of the bodiless `Heap.new` by its
contract, `call Heap.new(inout $heap, C$Tag, out x)`, and, when `C` has fields, `$heap$obj := x`
followed by the write of each field (`writeCmds`). The contract call takes the
input's allocation (`NewObj`): `Heap.new`'s outputs get the input's heap after the allocation
and its new object, and its free postconditions, which the call assumes, hold of them. The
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

variable {T : Stamps}

private theorem boolOr_opExprL {L : Type} : (boolOrFunc (T := Core.CoreLParams)).opExprL (L := L) =
    .op default ⟨"Bool.Or", default⟩ (some (LMonoTy.arrow .bool (.arrow .bool .bool))) := rfl

private theorem boolImplies_opExprL {L : Type} :
    (boolImpliesFunc (T := Core.CoreLParams)).opExprL (L := L) =
      .op default ⟨"Bool.Implies", default⟩ (some (LMonoTy.arrow .bool (.arrow .bool .bool))) := rfl

private theorem boolNot_opExprL {L : Type} : (boolNotFunc (T := Core.CoreLParams)).opExprL (L := L) =
    .op default ⟨"Bool.Not", default⟩ (some (LMonoTy.arrow .bool .bool)) := rfl

private theorem boolOr_func_opExprL {L : Type} :
    (boolOrFunc (T := Core.CoreLParams)).func.opExprL (L := L) =
      .op default ⟨"Bool.Or", default⟩ (some (LMonoTy.arrow .bool (.arrow .bool .bool))) := rfl

private theorem boolImplies_func_opExprL {L : Type} :
    (boolImpliesFunc (T := Core.CoreLParams)).func.opExprL (L := L) =
      .op default ⟨"Bool.Implies", default⟩ (some (LMonoTy.arrow .bool (.arrow .bool .bool))) := rfl

private theorem boolNot_func_opExprL {L : Type} :
    (boolNotFunc (T := Core.CoreLParams)).func.opExprL (L := L) =
      .op default ⟨"Bool.Not", default⟩ (some (LMonoTy.arrow .bool .bool)) := rfl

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

/-- `Heap.allocated(h, o)` evaluates to the model's operator on the heap and the object. -/
theorem apiEval_allocated {f : Fac} {xh : SortDenote f.model.tcInterp (heapTy.substTyVars
    f.tyVarVal)}
    {xo : SortDenote f.model.tcInterp (compositeTy.substTyVars f.tyVarVal)} :
    apiEval f [("$h", ⟨_, _, xh⟩), ("$o", ⟨_, _, xo⟩)] (allocatedT (apiVar "$h") (apiVar "$o")) =
      some (SemValue.ofBool f.model.tcInterp
        (f.model.opInterp "Heap.allocated" ((heapTy.arrow (compositeTy.arrow .bool)).substTyVars
            f.tyVarVal) xh xo)) := by
  letI := f.model.allInhabited
  refine (LExpr.denoteEval_eq_mk_iff (M := f) (τ := .bool) rfl).mpr
    ⟨fun x hx => ?hd, LExpr.typeCheck_to_HasTypeA (by
      simp only [allocatedT, apiCall, LExpr.mkApp, List.foldr_cons, List.foldr_nil, apiVar,
        LExpr.annotateFvars_app,
        LExpr.annotateFvars_op, LExpr.annotateFvars_read_identifier]
      rfl), Lambda.denote_eq_of_Denotes (v := ?v) ?hw
        ?hv⟩
  case hd =>
    simp only [allocatedT, apiCall, LExpr.mkApp, List.foldr_cons, List.foldr_nil, apiVar,
        LExpr.LExpr.getVars, LocShape.children_identifier, LocShape.vars_identifier, List.attach_nil, List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
            List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  case hw =>
    simp only [allocatedT, apiCall, LExpr.mkApp, apiVar, List.foldr,
      LExpr.annotateFvars, ValStore.ann, bindStore, List.lookup,
      Option.map]
    exact Denotes.app .nil (aty := compositeTy) (h_fn := LExpr.typeCheck_to_HasTypeA rfl)
      (h_arg := LExpr.typeCheck_to_HasTypeA rfl)
      (Denotes.app .nil (aty := heapTy) (h_fn := LExpr.typeCheck_to_HasTypeA rfl)
        (h_arg := LExpr.typeCheck_to_HasTypeA rfl) (.op .nil) (Denotes.read_var .nil)) (Denotes.read_var .nil)
  case hv =>
    have h1 := fvarVal_bindStore (f := f) (bs := [("$h", ⟨_, _, xh⟩), ("$o", ⟨_, _, xo⟩)])
      (n := "$h") (x := xh) rfl
    have h2 := fvarVal_bindStore (f := f) (bs := [("$h", ⟨_, _, xh⟩), ("$o", ⟨_, _, xo⟩)])
      (n := "$o") (x := xo) rfl
    simp only [LocShape.mapChildren_identifier, h1, h2]


/-- `Heap.new_exactly` over the API's variables: every object allocated in `$h'` is allocated
in `$h` or is `$r`. -/
private def newExactlyApiT : CExpr :=
  .quant Core.coreLoc .all "o" (some compositeTy) (LExpr.noTrigger Core.coreLoc)
    (impliesT (allocatedT (apiVar "$h'") (.bvar Core.coreLoc 0))
      (orT (allocatedT (apiVar "$h") (.bvar Core.coreLoc 0))
        (.eq Core.coreLoc (.bvar Core.coreLoc 0) (apiVar "$r"))))

/-- A derivation for an expression transports along an equality of expressions. -/
private theorem denotes_cast_core {tc : TyConstrInterp} {op : OpInterp tc}
    {fv : FreeVarVal Core.CoreLParams tc} {vt : TyVarVal} {e₁ e₂ : Core.Expression.Expr}
    {τ : LMonoTy} {v : TyDenote tc vt τ} {h₁ : e₁.HasTypeA [] τ} {h₂ : e₂.HasTypeA [] τ}
    (he : e₁ = e₂) (D : Denotes tc op fv vt .nil e₂ τ h₂ v) : Denotes tc op fv vt .nil e₁ τ h₁ v := by
  subst he
  exact D

/-- `Heap.new_exactly` holds when the model's `Heap.allocated` allocates in `$h'` only what it
allocates in `$h` and `$r`. -/
private theorem apiEval_newExactly {Γ : UnorderedProgram} {f : Fac} (hm : HeapApiModel Γ f)
    {x0 x1 : SortDenote f.model.tcInterp (heapTy.substTyVars f.tyVarVal)}
    {xv : SortDenote f.model.tcInterp (compositeTy.substTyVars f.tyVarVal)}
    (hex : ∀ xo, f.model.opInterp "Heap.allocated"
        ((heapTy.arrow (compositeTy.arrow .bool)).substTyVars f.tyVarVal) x1 xo = true →
      f.model.opInterp "Heap.allocated"
        ((heapTy.arrow (compositeTy.arrow .bool)).substTyVars f.tyVarVal) x0 xo = true ∨ xo = xv) :
    apiEval f [("$h", ⟨_, _, x0⟩), ("$h'", ⟨_, _, x1⟩), ("$r", ⟨_, _, xv⟩)] newExactlyApiT =
      some (HasBool.ttVal (P := Core.Expression) f) := by
  letI := f.model.allInhabited
  have hor : (boolOrFunc (T := Core.CoreLParams)).opExpr =
      .op default ⟨"Bool.Or", default⟩ (some (LMonoTy.arrow .bool (.arrow .bool .bool))) := rfl
  have himp : (boolImpliesFunc (T := Core.CoreLParams)).opExpr =
      .op default ⟨"Bool.Implies", default⟩ (some (LMonoTy.arrow .bool (.arrow .bool .bool))) := rfl
  have tc {Δ : List LMonoTy} {e : CExpr} {τ : LMonoTy} (h : LExpr.typeCheck Δ e = some τ) :
      e.HasTypeA Δ τ := LExpr.typeCheck_to_HasTypeA h
  let bs : List (String × SemValue) := [("$h", ⟨_, _, x0⟩), ("$h'", ⟨_, _, x1⟩), ("$r", ⟨_, _, xv⟩)]
  let fv := ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp (bindStore bs)
  let A (n : String) (x : TyDenote f.model.tcInterp f.tyVarVal compositeTy) : Bool :=
    f.model.opInterp "Heap.allocated"
      ((heapTy.arrow (compositeTy.arrow .bool)).substTyVars f.tyVarVal)
      (fv ⟨n, ()⟩ (heapTy.substTyVars f.tyVarVal)) x
  let F (x : TyDenote f.model.tcInterp f.tyVarVal compositeTy) : Bool :=
    f.model.opInterp "Bool.Implies" ((LMonoTy.arrow .bool (.arrow .bool .bool)).substTyVars
        f.tyVarVal)
      (A "$h'" x) (f.model.opInterp "Bool.Or"
        ((LMonoTy.arrow .bool (.arrow .bool .bool)).substTyVars f.tyVarVal) (A "$h" x)
        (@decide (x = fv ⟨"$r", ()⟩ (compositeTy.substTyVars f.tyVarVal))
          (Classical.propDecidable _)))
  refine (LExpr.denoteEval_eq_mk_iff (M := f) (τ := .bool) rfl).mpr
    ⟨fun x hx => ?hd, LExpr.typeCheck_to_HasTypeA (by
      simp only [newExactlyApiT, impliesT, orT, allocatedT, apiCall, LExpr.mkApp, List.foldr_cons,
        List.foldr_nil, apiVar, LExpr.noTrigger, boolOr_opExprL, boolImplies_opExprL,
        LExpr.annotateFvars_app, LExpr.annotateFvars_op, LExpr.annotateFvars_read_identifier,
        LExpr.annotateFvars_quant, LExpr.annotateFvars_bvar, LExpr.annotateFvars_eq,
        ]
      rfl),
      Lambda.denote_eq_of_Denotes (denotes_cast_core ?he (Denotes.all_decide (f := F)
        (m := ?qm) (name := ?qn) (tr := ?qt) (body := ?qb) (h := ?hq)
        (h_body := ?htb) fun x => ?body)) ?hv⟩
  case he =>
    simp only [newExactlyApiT, impliesT, orT, allocatedT, apiCall, LExpr.mkApp, List.foldr_cons,
      List.foldr_nil, apiVar, LExpr.noTrigger, boolOr_opExprL, boolImplies_opExprL,
      LExpr.annotateFvars_app, LExpr.annotateFvars_op, LExpr.annotateFvars_read_identifier,
      LExpr.annotateFvars_quant, LExpr.annotateFvars_bvar, LExpr.annotateFvars_eq]
    rfl
  case hq =>
    exact tc (by
      simp only [


        ]
      rfl)
  case htb =>
    exact tc (by rfl)
  case body =>
    simp only [
      ValStore.ann, bindStore,
      List.lookup, String.reduceBEq, BEq.rfl, Option.map, ground_toMonoTy (τ := heapTy) rfl,
      ground_toMonoTy (τ := compositeTy) rfl]
    have dalloc (n : String) : Denotes f.model.tcInterp f.model.opInterp fv f.tyVarVal
        (.cons x .nil) (allocatedT (.read Core.coreLoc ⟨n, ()⟩ (some heapTy)) (.bvar Core.coreLoc
            0))
        .bool (tc rfl) (A n x) :=
      Denotes.app _ (aty := compositeTy) (h_fn := by exact tc rfl) (h_arg := by exact tc rfl)
        (Denotes.app _ (aty := heapTy) (h_fn := by exact tc rfl) (h_arg := by exact tc rfl)
          (.op _) (Denotes.read_var _)) Denotes.bvar_zero
    exact Denotes.app _ (aty := .bool) (h_fn := by exact tc rfl) (h_arg := by exact tc rfl)
      (Denotes.app _ (aty := .bool) (h_fn := by exact tc rfl) (h_arg := by exact tc rfl) (.op _)
        (dalloc "$h'"))
      (Denotes.app _ (aty := .bool) (h_fn := by exact tc rfl) (h_arg := by exact tc rfl)
        (Denotes.app _ (aty := .bool) (h_fn := by exact tc rfl) (h_arg := by exact tc rfl) (.op _)
          (dalloc "$h"))
        (Denotes.eq_decide (h1 := by exact tc rfl) (h2 := by exact tc rfl) Denotes.bvar_zero
          (Denotes.read_var _)))
  case hd =>
    simp only [boolOr_opExprL, boolImplies_opExprL, newExactlyApiT, LExpr.noTrigger, impliesT, LExpr.mkApp, allocatedT, apiCall,
        List.foldr_cons, List.foldr_nil, apiVar, orT,
            LExpr.LExpr.getVars, LocShape.children_identifier, LocShape.vars_identifier, List.attach_nil, List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append, List.mem_cons,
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
        ((heapTy.arrow (compositeTy.arrow .bool)).substTyVars f.tyVarVal) x1 x) with h1 | h1
    · rw [h1, Bool.not_true]
      refine (hor' _ _).trans ?_
      rcases hex x h1 with h | h
      · rw [h]; rfl
      · rw [@decide_eq_true _ (Classical.propDecidable _) (h.trans er.symm)]
        exact Bool.or_true _
    · rw [h1, Bool.not_false]; rfl

/-- A renaming of API variables to variables of a store. -/
def apiRenameTo (m : List (String × String)) : Core.Expression.Ident → Option CExpr :=
  fun x => (m.lookup x.name).map apiVar

/-- An API term with its variables renamed by `m` evaluates in a store `σ` that binds each
renamed variable to the value `bs` binds the API variable to, as the term with `bs`. -/
theorem eval_apiRenameTo {f : Fac} {σ : Store} {e : CExpr} {m : List (String × String)}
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
@[expose] def heapNewEnsuresC : List CExpr :=
  let h := apiVar "h"
  let h0 := apiVar (Core.CoreIdent.mkOld "h").name
  let r := apiVar "r"
  let o : CExpr := .bvar Core.coreLoc 0
  [notT (allocatedT h0 r), allocatedT h r, .eq Core.coreLoc (tagOfT r) (apiVar "t"),
   .quant Core.coreLoc .all "o" (some compositeTy) (LExpr.noTrigger Core.coreLoc)
     (impliesT (allocatedT h o) (orT (allocatedT h0 o) (.eq Core.coreLoc o r))),
   growsT h0 h, onlyModifiesT h0 h locsNoneT]

/-- `Heap.new`'s postconditions as Core terms are the API terms of `NewObj` renamed to
`Heap.new`'s parameters. -/
private theorem heapNewEnsures_lowered :
    heapNewEnsuresC =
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
          (apiRenameTo [("$h", (Core.CoreIdent.mkOld "h").name), ("$h'", "h")])] := by
  simp [heapNewEnsuresC, notT, allocatedT, tagOfT, growsT, onlyModifiesT, newExactlyApiT, locsNoneT,
    orT, impliesT, apiCall, LExpr.mkApp, apiVar, apiRenameTo, WFLFunc.opExprL, LFuncG.opExprL,
    LFuncG.opExpr, LFuncDefined.opExpr, LExpr.replaceMetadata1, List.lookup, Option.map,
    String.reduceBEq, LExpr.noTrigger]

/-- The postconditions of `Heap.new` hold in a store whose `old h`, `h`, `r` and `t` hold the
heap before an allocation of `Γ`, the heap after it, the new object and its tag. -/
private theorem heapNewEnsures_hold {Γ : UnorderedProgram} {f : Fac}
    (hm : HeapApiModel (Program.unordered Γ).ctx f)
    {P : Store} {h0 h1 v tv : SemValue} {c : TypeName}
    (hP0 : P ⟨(Core.CoreIdent.mkOld "h").name, ()⟩ = some h0) (hP1 : P ⟨"h", ()⟩ = some h1)
    (hPr : P ⟨"r", ()⟩ = some v) (hPt : P ⟨"t", ()⟩ = some tv)
    (hn : NewObj f h0 c v h1)
    (htv : apiEval f [] (tagConst c) = some tv) :
    ∀ e ∈ heapNewEnsuresC,
      Core.Expression.eval f P e = some (HasBool.ttVal (P := Core.Expression) f) := by
  obtain ⟨hfresh, halloc, htag, hexact, hgrows, hmod⟩ := hn
  intro e hc
  rw [heapNewEnsures_lowered] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h | h | h | h <;> rw [h]
  · rw [eval_apiRenameTo (bs := [("$h", h0), ("$o", v)]) (fun x ty hx => ?_)]
    · exact eval_notT hm hfresh
    · simp only [notT, WFLFunc.opExprL, LFuncG.opExprL, LFuncG.opExpr, LFuncDefined.opExpr, allocatedT, apiCall,
        LExpr.mkApp, List.foldr_cons, List.foldr_nil, apiVar,
            LExpr.freeVars_read_identifier, LExpr.freeVars_app, LExpr.freeVars_op,
      List.nil_append, List.cons_append, List.mem_cons, Prod.mk.injEq,
                List.not_mem_nil, or_false] at hx
      rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨_, rfl, hP0⟩
      · exact ⟨_, rfl, hPr⟩
  · rw [eval_apiRenameTo (bs := [("$h", h1), ("$o", v)]) (fun x ty hx => ?_)]
    · exact halloc
    · simp only [allocatedT, apiCall, LExpr.mkApp, List.foldr_cons, List.foldr_nil, apiVar,
        LExpr.freeVars_read_identifier, LExpr.freeVars_app, LExpr.freeVars_op,
      List.nil_append, List.cons_append,
            List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
      rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨_, rfl, hP1⟩
      · exact ⟨_, rfl, hPr⟩
  · rw [eval_apiRenameTo (bs := [("$o", v), ("$t", tv)]) (fun x ty hx => ?_)]
    · obtain ⟨hvr, -⟩ := allocated_isRef halloc
      obtain ⟨w, hw, hwt⟩ := apiCall_typed (f := f) (bs := [("$o", v)]) (n := "Composite.tag")
        (res := tagTy) (.cons ⟨v, apiEval_var (n := "$o").2 ⟨rfl, hvr.1⟩, hvr⟩ .nil) rfl
      obtain ⟨u, hu, hue⟩ := apiEval_op (f := f) (n := s!"{c}$Tag") (ty := tagTy) rfl
      obtain rfl : u = tv := Option.some.inj ((hue []).symm.trans htv)
      have hw' : apiEval f [("$o", v), ("$t", u)] (tagOfT (apiVar "$o")) = some w :=
        (LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) _ fun y ty hy => by
          simp only [tagOfT, apiCall, LExpr.mkApp, List.foldr_cons, List.foldr_nil, apiVar,
              LExpr.freeVars_read_identifier, LExpr.freeVars_app, LExpr.freeVars_op,
      List.nil_append, List.mem_cons,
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
    · simp only [LExpr.freeVars_read_identifier, LExpr.freeVars_app, LExpr.freeVars_op,
      LExpr.freeVars_eq, tagOfT, apiCall, LExpr.mkApp, List.foldr_cons, List.foldr_nil, apiVar,
        List.nil_append, List.cons_append, List.mem_cons,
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
      have hoty : IsOfTy f ⟨_, compositeTy.substTyVars f.tyVarVal, xo⟩ compositeTy :=
        (isOfTy_iff rfl).2 ⟨rfl, rfl⟩
      have hal : ∀ (xh : SortDenote f.model.tcInterp (heapTy.substTyVars f.tyVarVal)),
          apiHolds f [("$h", ⟨_, _, xh⟩), ("$o", ⟨_, _, xo⟩)] (allocatedT (apiVar "$h") (apiVar
              "$o")) ↔
            f.model.opInterp "Heap.allocated"
              ((heapTy.arrow (compositeTy.arrow .bool)).substTyVars f.tyVarVal) xh xo = true :=
          fun xh =>
        ⟨fun h => SemValue.ofBool_injective (Option.some.inj (apiEval_allocated.symm.trans h)),
         fun h => apiEval_allocated.trans (by rw [h]; rfl)⟩
      rcases hexact _ hoty ((hal x1).2 hxo) with h | h
      · exact .inl ((hal x0).1 h)
      · exact .inr (eq_of_heq (SemValue.mk.inj h).2.2)
    · simp only [boolOr_opExprL, boolImplies_opExprL, newExactlyApiT, LExpr.noTrigger, impliesT, LExpr.mkApp,
        allocatedT, apiCall, List.foldr_cons, List.foldr_nil, apiVar,
            orT, LExpr.freeVars_read_identifier, LExpr.freeVars_bvar, LExpr.freeVars_app, LExpr.freeVars_op,
      LExpr.freeVars_eq, LExpr.freeVars_quant, List.nil_append, List.append_nil,
                List.cons_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
      rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨_, rfl, hP1⟩
      · exact ⟨_, rfl, hP0⟩
      · exact ⟨_, rfl, hPr⟩
  · rw [eval_apiRenameTo (bs := [("$h", h0), ("$h'", h1)]) (fun x ty hx => ?_)]
    · exact hgrows
    · simp only [growsT, apiCall, LExpr.mkApp, List.foldr_cons, List.foldr_nil, apiVar,
        LExpr.freeVars_read_identifier, LExpr.freeVars_app, LExpr.freeVars_op,
      List.nil_append, List.cons_append,
            List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
      rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨_, rfl, hP0⟩
      · exact ⟨_, rfl, hP1⟩
  · rw [eval_apiRenameTo (bs := [("$h", h0), ("$h'", h1)]) (fun x ty hx => ?_)]
    · exact hmod
    · simp only [onlyModifiesT, apiCall, LExpr.mkApp, List.foldr_cons, List.foldr_nil, apiVar,
        locsNoneT, LExpr.freeVars_read_identifier, LExpr.freeVars_app, LExpr.freeVars_op,
      List.nil_append,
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
  simp only [heapNew, heapNewEnsures, notT, WFLFunc.opExprL, LFuncG.opExprL, LFuncG.opExpr,
      LFuncDefined.opExpr, allocatedT, apiCall, LExpr.mkApp, List.foldr_cons, List.foldr_nil, mkFvar,
          tagOfT, LExpr.noTrigger, impliesT, orT, growsT,
          onlyModifiesT, locsNoneT,
              List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.contains_eq_mem,
                  List.mem_cons, List.not_mem_nil, or_false, Bool.decide_or, Bool.not_or,
                      HasFvars.getFvars, LocExpr.fvs, Lambda.LExpr.getVars_op, Lambda.LExpr.getVars_bvar,
      Lambda.LExpr.getVars_read, Lambda.LExpr.getVars_quant,
      Lambda.LExpr.getVars_app, Lambda.LExpr.getVars_eq,
      Location.vars_var, Location.children_var,
      List.flatMap_nil, List.mem_map, List.any_cons,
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
  simp only [procConstrained, Program.ctx, mono, heapTy, heapNew, tagTy, compositeTy,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          BEq.rfl, List.find?_cons_of_pos, constrainedName?, Option.filter, conTyName?,
              List.any_eq_true, beq_iff_eq, List.map_cons, List.map_nil, Prod.mk.injEq,
                  List.cons.injEq, ite_eq_right_iff, reduceCtorEq, imp_false, not_exists, not_and,
                      and_true]
  exact ⟨⟨hHc, fun c h => (hc.1 c h).1.2⟩, hHc, fun c h => (hc.1 c h).1.1⟩

/-- The entry store of a call of `Heap.new` on the heap `h` and the tag `t`, with the object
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

/-- The store `Heap.new`'s postconditions read, over a store `X` that binds `h` to the heap after
the call, `r` to the object and `t` to the tag: `old h` the heap at entry, and those. -/
private theorem newPost_values (Γ : UnorderedProgram) (h t n : SemValue) {r h' : SemValue}
    {X : Store} (hXh : X ⟨"h", ()⟩ = some h') (hXr : X ⟨"r", ()⟩ = some r) :
    let P := postStore (entryOld Γ [ident "h", ident "t"] [ident "h", ident "r"] (newEntry h t n)) X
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
    simp [hXh, ident]
  · simp only [P, postStore, entryOld, hnone "r" (by decide)]
    simp [hXr, ident]
  · simp only [P, postStore, entryOld, hnone "t" (by decide)]
    simp [newEntry, bind, ident]

/-- The stamped store after a call of `Heap.new`, with the heap component bound, binds `h` to the
heap after the call and `r` to the object. -/
private theorem newExit_values {T : Stamps} (h t n r h' hb : SemValue) :
    T.bind (bindHeap (newExit h t n r h') hb) ⟨"h", ()⟩ = some h' ∧
      T.bind (bindHeap (newExit h t n r h') hb) ⟨"r", ()⟩ = some r := by
  have hne {n : String} (hn : n.length < 4) : ∀ z, (⟨n, ()⟩ : Core.Expression.Ident) ≠ oldIdent z :=
    fun z e => old_ne (g := z.name) hn (congrArg Identifier.name e).symm
  simp only [Stamps.bind_of_ne (hne (n := "h") (by decide)),
    Stamps.bind_of_ne (hne (n := "r") (by decide))]
  simp [bindHeap, newExit, bind, heapIdent, ident]

/-- The erasure in `Γ` keeps the postconditions of `Heap.new` for the program `Γ₀` when it keeps
their types: `Heap`, `$Composite`, `Tag`, `bool`, `Locs` and the erased type of each field of
`Γ₀`. Its state-reading functions have plain names, and no constrained type is named `$Composite`,
so the binder of `Heap.new_exactly` has no range (`quantRange`). -/
private theorem eraseExpr_heapNewEnsures {Γ : UnorderedProgram}
    (hS : Γ.sfNamesPlain = true)
    (hH : eraseMono Γ heapTy = heapTy) (hR : eraseMono Γ compositeTy = compositeTy)
    (hT : eraseMono Γ tagTy = tagTy) (hB : eraseMono Γ .bool = .bool)
    (hL : eraseMono Γ locsTy = locsTy) (hK : ∀ c ∈ Γ.constrained, c.name ≠ "$Composite") :
    ∀ post ∈ heapNewEnsures, eraseExpr Γ post.cond ∈ heapNewEnsuresC := by
  intro post hpost
  have hor : (boolOrFunc (T := Core.CoreLParams)).opExpr =
      .op default ⟨"Bool.Or", default⟩ (some (LMonoTy.arrow .bool (.arrow .bool .bool))) := rfl
  have himp : (boolImpliesFunc (T := Core.CoreLParams)).opExpr =
      .op default ⟨"Bool.Implies", default⟩ (some (LMonoTy.arrow .bool (.arrow .bool .bool))) := rfl
  have hnot : (boolNotFunc (T := Core.CoreLParams)).opExpr =
      .op default ⟨"Bool.Not", default⟩ (some (LMonoTy.arrow .bool .bool)) := rfl
  have hq : ∀ s, quantRange Γ (some compositeTy) s = none := by
    intro s
    have hk : Γ.constrained.any (·.name == "$Composite") = false :=
      List.any_eq_false.mpr fun c hc h => hK c hc (beq_iff_eq.mp h)
    simp [quantRange, binderTags, isObjBinder, compositeTy, nullableName, hk]
  simp only [heapNewEnsures, List.mem_cons, List.not_mem_nil, or_false] at hpost
  rcases hpost with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [UnorderedProgram.findStateFunc?_eq_none_of_not_plain hS, plainName, boolOr_opExprL,
      boolImplies_opExprL,
      boolNot_opExprL, eraseExpr, LocExpr.lower, Location.lower, heapNewEnsuresC, apiVar,
          List.mem_cons, notT, orT, impliesT, allocatedT, tagOfT, growsT,
    onlyModifiesT, locsNoneT, apiCall, LExpr.mkApp, mkFvar,
    LExpr.noTrigger, eraseMono_arrow, hR, hH, hT, hB, hL, guardObj, binderTags, isObjBinder,
    guardRange, hq]

/-- No constrained type of the output of `run` is named `$Composite` (`heapNewClean`). -/
private theorem run_constrained_ne_composite {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    ∀ c ∈ (Program.unordered Γ').ctx.constrained, c.name ≠ "$Composite" := by
  have hc := run_heapNewClean hrun
  simp only [heapNewClean, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    Bool.or_eq_true, beq_iff_eq, not_or] at hc
  intro c h
  have h' : c ∈ Γ'.constrained := h
  rw [(run_keeps hrun).2] at h'
  exact (hc.1 c h').1.1

/-- `bind` updates a bound name. -/
private theorem bind_update {σ : Store} {x : Core.Expression.Ident} {u v : SemValue}
    (hx : σ x = some u) : UpdateState Core.Expression σ x v (bind σ x v) :=
  .update hx (by simp [bind]) fun y hy => by simp [bind, Ne.symm hy]

/-- `bind` initializes an unbound name. -/
private theorem bind_init {σ : Store} {x : Core.Expression.Ident} {v : SemValue}
    (hx : σ x = none) : InitState Core.Expression σ x v (bind σ x v) :=
  .init hx (by simp [bind]) fun y hy => by simp [bind, Ne.symm hy]

/-- A call of `Heap.new` from a store whose `$heap` holds the heap `h`, on the tag `tv` of
`c`, into `x`, whose value `u` is safe in the caller's heap component `hp` and
enters as the value of its output, takes its contract: its outputs get the heap `h'` and the
object `v`, and the heap component becomes `h'`, which grows the caller's heap component `hp`
(`CortexGrows`) and holds the callee's store safely. -/
private theorem newCall_runs {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    {σ : Store} {hp h tv v h₁ h' : SemValue} {ex : Option SemValue} {x : Core.Expression.Ident}
    {c : TypeName} {md : MD} (hh : σ (ident heapVar) = some h) {u : SemValue} (hx : σ x = some u)
    (hxn : ident heapVar ≠ x)
    (htv : apiEval f [] (tagConst c) = some tv) (hht : IsOfTy f h heapTy)
    (hvt : IsOfTy f v compositeTy) (hh1t : IsOfTy f h₁ heapTy) (hh't : IsOfTy f h' heapTy)
    (hgr : CortexGrows (Program.unordered Γ').ctx f hp h')
    (hus : SafeRef f hp u) (hss : StoreSafe f h' (newExit h tv u v h₁))
    (hxt : HasVal.valueOfStoredTy (P := Core.Expression) f σ x v) :
    CallProc (Program.unordered Γ').ctx ⟨⟨σ, f⟩, hp, ex, T⟩ [ident heapVar, x] heapNewName
      [mkFvar heapVar, tagConst c] md ⟨⟨bind (bind σ (ident heapVar) h₁) x v, f⟩, h', ex, T⟩
      (requiresEvents (Program.unordered Γ').ctx heapNew md f (bindHeap (newEntry h tv u) hp) ++
        checkEvents (Program.unordered Γ').ctx
          (entryChecks (Program.unordered Γ').ctx heapNew) f (heapStore (newEntry h tv u) hp) ++
        assumeEnsuresEvents (Program.unordered Γ').ctx heapNew f (newEntry h tv u)
          hp (bindHeap (newExit h tv u v h₁) h')) := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  have hm : eraseMono (Program.unordered Γ').ctx = eraseMono Γ :=
    eraseMono_congr (Γ₁ := (Program.unordered Γ').ctx) (Γ₂ := Γ) hc hk
  have hH := hm ▸ run_eraseMono_heapTy hrun
  have hR := hm ▸ run_eraseMono_compositeTy hrun
  have hT := hm ▸ run_eraseMono_tagTy hrun
  have hG := callGlobals_heapNew hrun
  have hev : ∀ e : Expr, e = tagConst c → Core.Expression.eval f σ (eraseExpr (Program.unordered
      Γ').ctx e) = some tv := by
    rintro e rfl
    have he : eraseExpr (Program.unordered Γ').ctx (tagConst c) = tagConst c := by
      simp [UnorderedProgram.findStateFunc?_tagConst
        (Γ := (Program.unordered Γ').ctx) (run_sfNamesPlain' (Γ' := Γ') hrun), eraseExpr,
            LocExpr.lower, tagConst, hT]
    rw [he]
    exact (LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) _ fun y ty hy => by
      simp [tagConst] at hy).trans htv
  have hfp : (Program.unordered Γ').ctx.findProcedure? heapNewName = some heapNew :=
    run_findProcedure_heapNew (Γ := Γ) (Γ' := Γ') hrun
  have htvt : IsOfTy f tv tagTy := by
    obtain ⟨-, τ, hτ, -, rfl⟩ := (LExpr.denoteEval_eq_some_iff (T := Core.CoreLParams)).mp htv
    simp only [tagConst, LExpr.annotateFvars_op] at hτ
    cases hτ
    exact ⟨rfl, by simp [LTy.toMonoType?, LExpr.denoteEvalResult,
      ground_toMonoTy (τ := tagTy) rfl]⟩
  refine .abstract (outs := [h₁, v]) (σG := σ) hfp rfl ?frame ?safe ?havoc hh't hgr hss
    (by simp [hxn])
    (.read_some (by simp [newExit, bind, ident]) hh1t.1
      (.read_some (by simp [newExit, bind, ident]) hvt.1 .read_none)) ?back (.cons ⟨h, _, hh, hht, hh1t⟩ (.cons hxt .nil)) ?upd
  case frame =>
    obtain ⟨prev, ty, hp', hpt, -⟩ := hxt
    rw [hx] at hp'
    cases hp'
    refine ⟨[], [h, tv], [u], emptyStore, bind (bind emptyStore (ident "h") h) (ident "t") tv,
      by rw [hG]; exact .read_none, by rw [hG]; exact .init_none, ?_, ?_, ?_, ?_⟩
    · refine .eval_some (fun y hy => ?_) ?_ (.eval_some (fun y hy => ?_) (hev _ rfl) .eval_none)
      · simp only [HasFvars.getFvars, eraseExpr, LocExpr.lower, Location.lower, mkFvar,
          Option.map_none, LExpr.LExpr.getVars, LocShape.children_identifier,
          LocShape.vars_identifier, List.attach_nil, List.flatMap_nil, List.append_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hy
        subst hy; show (σ (ident heapVar)).isSome = true; rw [hh]; rfl
      · exact LExpr.denoteEval_fvar hh hht.1
      · simp [UnorderedProgram.findStateFunc?_tagConst
        (Γ := (Program.unordered Γ').ctx) (run_sfNamesPlain' (Γ' := Γ') hrun), eraseExpr,
            LocExpr.lower, tagConst, hT, HasFvars.getFvars,
          ] at hy
    · exact .init_some (bind_init rfl) (.init_some (bind_init (by simp [bind, ident, emptyStore]))
        .init_none)
    · rw [show outOnlyLhs heapNew [ident heapVar, x] = [x] by
        simp [outOnlyLhs, heapNew, ident]]
      exact .read_some hx hpt.1 .read_none
    · rw [show chosenOutputs heapNew = [(ident "r", mono compositeTy)] by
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
  case upd =>
    exact .update_some (bind_update hh)
      (.update_some (bind_update (u := u) (by simp [bind, Ne.symm hxn, hx])) .update_none)
  case back =>
    exact ⟨[], by rw [hG]; exact .read_none, by rw [hG]; exact .update_none⟩

/-- Closedness reads only the composites and the constrained types. -/
theorem heapClosed_congr {Γ₁ Γ₂ : UnorderedProgram} (hc : Γ₁.composites = Γ₂.composites)
    (hk : Γ₁.constrained = Γ₂.constrained) (he : ∀ t ∈ elemTys Γ₂, t ∈ elemTys Γ₁) {f : Fac}
    {h : SemValue} (hcl : HeapClosed Γ₁ f h) : HeapClosed Γ₂ f h := by
  have hf : Γ₁.findField? = Γ₂.findField? := by
    funext r; simp only [UnorderedProgram.findField?, UnorderedProgram.findComposite?, hc]
  have hfm : fieldMonoTy Γ₁ = fieldMonoTy Γ₂ := by
    funext d; simp only [fieldMonoTy, eraseMono_congr hc hk]
  unfold HeapClosed at hcl ⊢
  rw [← hf, ← hfm]
  exact ⟨hcl.1, fun t ht => hcl.2 t (he t ht)⟩

/-- The checks after a call of `Heap.new` are check-only assertions (`check`). -/
private theorem callPostChecks_heapNew {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    (vars : List (String × String)) (lhs : List Core.Expression.Ident) (md : MD) (hl : lhs.length =
        2) :
    ∀ c ∈ callPostChecks (Program.unordered Γ').ctx vars lhs heapNewName md,
      ∃ l e m, c = .check l e m := by
  have hpost : ∀ c ∈ ((procConstrained (Program.unordered Γ').ctx heapNewName).2.zip lhs).flatMap
      (fun (tx : Option String × Core.Expression.Ident) => (match tx.1 with
        | some t => checkOf (Program.unordered Γ').ctx false t (mkFvar tx.2.name) md
        | none => []) ++
        if vars.lookup tx.2.name == tx.1 then [] else
          checkVar (Program.unordered Γ').ctx vars true tx.2 md), ∃ l e m, c = .check l e m := by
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
    {h₀ : SemValue}
    (h : ∀ q ∈ p.ensures, Core.Expression.eval f
      (postStore (entryOld Γ (p.inputs.map Prod.fst) (p.outputs.map Prod.fst) σ₀)
        ((Stamps.init σ₀ h₀).bind σ₁))
      (eraseExpr Γ q.cond) = some (HasBool.ttVal (P := Core.Expression) f)) :
    HTrace [] (assumeEnsuresEvents Γ p f σ₀ h₀ σ₁) := by
  rw [assumeEnsuresEvents]
  unfold postEventsAt
  generalize p.ensures = es at h ⊢
  induction es with
  | nil => exact .nil
  | cons q qs ih =>
    exact .assume (h q (.head _)) (ih fun q' hq => h q' (.tail _ hq))

/-- The postconditions of `Heap.new` have no time binder. -/
theorem heapNewEnsures_timePure : ∀ q ∈ heapNew.ensures, q.cond.timePure = true := by
  simp only [heapNew, heapNewEnsures, List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

/-- The postconditions of `Heap.new` name neither the heap variable. -/
private theorem heapNewEnsuresC_heapIdent {c : CExpr} (hc : c ∈ heapNewEnsuresC) (ty : Option LMonoTy) :
    (heapIdent, ty) ∉ c.freeVars := by
  simp only [heapNewEnsuresC, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [apiVar, notT, orT, impliesT, allocatedT, tagOfT, growsT, onlyModifiesT, locsNoneT, apiCall,
      freeVars_mkApp_cexpr, LExpr.freeVars_app, LExpr.freeVars_op, LExpr.freeVars_eq,
      LExpr.freeVars_quant, heapIdent, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr, LExpr.noTrigger,
      boolOr_opExprL, boolImplies_opExprL, boolNot_opExprL]

/-- The assumptions of `Heap.new`'s postconditions after a call that takes an allocation hold. -/
private theorem newEnsures_htrace {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hm : HeapApiModel (Program.unordered Γ).ctx f) {h tv v h' : SemValue} {c : TypeName}
    (hn : NewObj f h c v h') (htv : apiEval f [] (tagConst c) = some tv) (n : SemValue) :
    HTrace [] (assumeEnsuresEvents (Program.unordered Γ').ctx heapNew f (newEntry h tv n)
      h₀ (bindHeap (newExit h tv n v h') hb)) := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  have hm' : eraseMono (Program.unordered Γ').ctx = eraseMono Γ :=
    eraseMono_congr (Γ₁ := (Program.unordered Γ').ctx) (Γ₂ := Γ) hc hk
  have he := eraseExpr_heapNewEnsures (Γ := (Program.unordered Γ').ctx)
    (hS := run_sfNamesPlain' (Γ' := Γ') hrun)
    (hm' ▸ run_eraseMono_heapTy hrun) (hm' ▸ run_eraseMono_compositeTy hrun)
    (hm' ▸ run_eraseMono_tagTy hrun) (hm' ▸ run_eraseMono_bool hrun)
    (hm' ▸ run_eraseMono_locsTy hrun) (run_constrained_ne_composite hrun)
  obtain ⟨hXh, hXr⟩ := newExit_values (T := Stamps.init (newEntry h tv n) h₀) h tv n v h' hb
  obtain ⟨h0, h1, hr, ht⟩ := newPost_values (Program.unordered Γ').ctx h tv n hXh hXr
  exact assumes_htrace fun p hp => heapNewEnsures_hold hm h0 h1 hr ht hn htv _ (he p hp)

/-- A test between two classes is their subtyping. -/
private theorem isSubtypeTy_tcon (p : UnorderedProgram) (a b : TypeName) :
    p.isSubtypeTy (tcon a) (tcon b) = p.isSubtype a b := by
  unfold UnorderedProgram.isSubtypeTy
  generalize arrayDepth _ + _ = n
  cases n <;> simp [UnorderedProgram.isSubtypeTy.go, tcon]

/-- That the fields of the allocated objects meet their constraints reads only the composites and
the constrained types. The two programs have the same state-reading functions. -/
theorem heapConstrained_congr {Γ₁ Γ₂ : UnorderedProgram} (hc : Γ₁.composites = Γ₂.composites)
    (hk : Γ₁.constrained = Γ₂.constrained) (hs : Γ₁.stateFunctions = Γ₂.stateFunctions)
    {f : Fac} {h : SemValue} :
    HeapConstrained Γ₁ f h ↔ HeapConstrained Γ₂ f h := by
  have hf : Γ₁.findField? = Γ₂.findField? := by
    funext r; simp only [UnorderedProgram.findField?, UnorderedProgram.findComposite?, hc]
  have hm := eraseMono_congr hc hk
  have hfm : fieldMonoTy Γ₁ = fieldMonoTy Γ₂ := by funext d; simp only [fieldMonoTy, hm]
  have he : eraseExpr Γ₁ = eraseExpr Γ₂ := eraseExpr_congr hc hk hs
  have hcc : CheckedConstraint Γ₁ = CheckedConstraint Γ₂ := by
    funext f t w; simp only [CheckedConstraint, hk, he, readTy_congr hc hk he]
  simp only [HeapConstrained, ObjConstrained, isSubtypeTy_tcon, isSubtype_congr hc, hc, hf, hfm,
    hcc]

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
        funext f σ e; unfold ceval; rw [ctx_eraseExpr]
      exact hce' ▸ hce

/-- The writes of a `new` keep the heap a heap, and allocate in the heap after them exactly the
objects allocated in the heap before them. -/
private theorem newWrites_alloc {Γ : UnorderedProgram} {f : Fac} (hm : HeapApiModel Γ f)
    {σ : Store} {h o : SemValue} {inits : List (FieldRef × Expr)} (ho : IsOfTy f o compositeTy) :
    ∀ {fs : List (FieldRef × FieldDecl)} {h₁ h' : SemValue}, IsOfTy f h₁ heapTy →
      NewWrites Γ f σ h o inits fs h₁ h' → IsOfTy f h' heapTy ∧ ∀ p, IsOfTy f p compositeTy →
        (apiHolds f [("$h", h'), ("$o", p)] (allocatedT (apiVar "$h") (apiVar "$o")) ↔
          apiHolds f [("$h", h₁), ("$o", p)] (allocatedT (apiVar "$h") (apiVar "$o")))
  | [], _, _, hh, hw => by cases hw; exact ⟨hh, fun _ _ => .rfl⟩
  | (r, d) :: _, h₁, _, hh, ⟨_, w, h₂, hd, _, _, _, hw, hwr, hrest⟩ => by
    obtain ⟨hh', hiff⟩ := newWrites_alloc hm ho (write_isHeap hwr) hrest
    refine ⟨hh', fun p hp => (hiff p hp).trans ?_⟩
    simp only [apiHolds]
    rw [hm.writeKeepsAllocated r d (findField?_mem hd) h₁ o w h₂ p hh ho hw hp hwr]

/-- The lowered writes of a `new` (`writeSet`), with their checks, run from a store whose
`$heap` holds the heap `h₁` after the allocation and whose variable `X`, the receiver of the
writes, holds the new object `o`, when each initializer evaluates there to the value the input's
write takes and names no variable with the prefix `$heap`. They reach a store that differs only at
`$heap`, which holds the heap after the writes; their events are assertions. -/
private theorem writes_run {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEvalVar (P := Core.Expression) f) (vars' : List (String × String))
    {σ : Store} {h o hp : SemValue} {ex : Option SemValue}
    {inits : List (FieldRef × Expr)} {md : MD} (ho : IsOfTy f o compositeTy)
    {X : Core.Expression.Ident} (hX : X ≠ ident heapVar) :
    ∀ {fs : List (FieldRef × FieldDecl)} {wss : List (List IRCmd)} {h₁ h' : SemValue}
      {σ' : Store}, NewWrites Γ f σ h o inits fs h₁ h' →
      List.Rel₂ (fun (rd : FieldRef × FieldDecl) ws => ∃ e, inits.lookup rd.1 = some e ∧
        ws = [writeSet Γ rd.1 rd.2 (mkFvar X.name) e md]) fs wss →
      (∀ rd ∈ fs, ∀ e, inits.lookup rd.1 = some e → ExprOffHeap (eraseExpr Γ e) ∧
        ∀ w, ceval Γ f σ e = some w → Core.Expression.eval f σ' (eraseExpr Γ e) = some w) →
      σ' (ident heapVar) = some h₁ → σ' X = some o → IsOfTy f h₁ heapTy →
      ∃ σ'' evs, RunsNormally (Program.unordered Γ').ctx ⟨⟨σ', f⟩, hp, ex, T⟩
          (wss.flatten.flatMap (checkedCmd (Program.unordered Γ').ctx vars')) ⟨⟨σ'', f⟩, hp, ex, T⟩
          evs ∧ HTrace [] evs ∧ σ'' (ident heapVar) = some h' ∧
        ∀ y, y ≠ ident heapVar → σ'' y = σ' y
  | [], _, _, _, σ', hw, .nil, _, hh, _, _ => by
    cases hw
    exact ⟨σ', [], .nil, .nil, hh, fun _ _ => rfl⟩
  | (r, d) :: fs, _ :: wss, h₁, h', σ', ⟨e, w, h₂, hd, hie, hce, _, hwt, hwr, hrest⟩,
      .cons ⟨e', hie', hws⟩ hr, hev, hh, hob, hht => by
    subst hws
    have hee : e' = e := Option.some.inj (hie'.symm.trans hie)
    subst e'
    obtain ⟨heo, hev₁⟩ := hev (r, d) (.head _) e hie
    have hE := hev₁ w hce
    obtain ⟨hc, hk⟩ := run_keeps hrun
    have hm' : eraseMono (Program.unordered Γ').ctx = eraseMono Γ :=
      eraseMono_congr (Γ₁ := (Program.unordered Γ').ctx) (Γ₂ := Γ) hc hk
    have hx' : eraseExpr (Program.unordered Γ').ctx = eraseExpr Γ :=
      (ctx_eraseExpr Γ').trans (run_erase hrun).2.1
    have hwT := eraseExpr_writeT (Γ := (Program.unordered Γ').ctx) (r := r) (a := heapVar)
      (o := mkFvar X.name) (e := e) (hm' ▸ run_eraseMono_heapTy hrun)
      (hm' ▸ run_eraseMono_compositeTy hrun)
      (hm' ▸ run_eraseMono_field hrun hd) (run_sfNamesPlain' (Γ' := Γ') hrun)
    have hXe : eraseExpr (Program.unordered Γ').ctx (mkFvar X.name) = apiVar X.name := by
      simp [eraseExpr, LocExpr.lower, Location.lower, mkFvar, apiVar]
    have hh₂ := write_isHeap hwr
    have hset : EvalCmdE Core.Expression f σ'
        (.set (ident heapVar) (.det (eraseExpr (Program.unordered Γ').ctx
          (writeT (fieldMonoTy Γ d) (mkFvar heapVar) (mkFvar X.name)
            (fieldConst r (fieldMonoTy Γ d)) e))) (MetaData.toCore md)) (bind σ' (ident heapVar) h₂) [] := by
      rw [hwT, hXe, hx']
      exact set_runs hwf ((eval_writeT_api hht ho hwt (LExpr.denoteEval_fvar hh hht.1)
        (LExpr.denoteEval_fvar hob ho.1) hE).trans hwr) hh hht hh₂
    obtain ⟨ev₂, r₂, t₂⟩ := set_checked_runs (Γ := (Program.unordered Γ').ctx) (ρ := ⟨σ', f⟩)
      (hp := hp) (ex := ex) (vars := vars') rfl hset
      (bind_safe (safeRef_of_isOfTy hh₂ (by decide) (by decide) (by decide)))
      (heapIdent_ne_none hh) (heapIdent_ne_none (σ := bind σ' (ident heapVar) h₂) (h := h₂)
        (by simp [bind]))
    have hoff : ∀ y, y ≠ ident heapVar → bind σ' (ident heapVar) h₂ y = σ' y := fun y hy => by
      simp [bind, hy]
    obtain ⟨σ'', ev₃, r₃, t₃, hh'', hk''⟩ := writes_run hrun hwf vars' (ex := ex) ho hX hrest hr
      (fun rd hrd e he => ⟨(hev rd (.tail _ hrd) e he).1, fun w hw => by
        rw [eval_offHeap (hev rd (.tail _ hrd) e he).1 fun y hy => hoff y (ne_heapVar hy)]
        exact (hev rd (.tail _ hrd) e he).2 w hw⟩)
      (by simp [bind]) (by rw [hoff _ hX]; exact hob) hh₂
    refine ⟨σ'', ev₂ ++ ev₃, ?_, ?_, hh'', fun y hy => (hk'' y hy).trans (hoff y hy)⟩
    · have hl : ([writeSet Γ r d (mkFvar X.name) e md] ++ wss.flatten).flatMap
          (checkedCmd (Program.unordered Γ').ctx vars') =
          checkedCmd (Program.unordered Γ').ctx vars'
            (.cmd (.set (.var (ident heapVar)) (.det (writeT (fieldMonoTy Γ d) (mkFvar heapVar)
              (mkFvar X.name) (fieldConst r (fieldMonoTy Γ d)) e)) md)) ++
          wss.flatten.flatMap (checkedCmd (Program.unordered Γ').ctx vars') := by
        simp [writeSet, setTo]
      rw [List.flatten_cons, hl]
      exact r₂.append r₃
    · simpa using t₂.append t₃

/-- An allocation of the input is simulated by its lowering, each lowered command with its
checks for the output's constrained variables `vars'`. The lowering runs from a state related
to the input's, whose temporaries `ts` have the prefix `$heap` and whose heap is closed and
allocates finitely many objects, in a factory that is a lawful model of the heap API, and reaches
a state related to the input's after the allocation and the writes of the new object's
fields. The initializers of the `new` read neither the variable it writes
nor a name with the prefix `$heap`, so that they have, after the allocation, the values the
input's writes take before it. Its events are the input's with assertions and true assumptions
inserted: the assumptions are `Heap.new`'s postconditions, which hold of the heap and the
object of the input's allocation. The relation runs both programs as the part it reads
(`Program.ctx`). -/
theorem new_simulates {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    (vars' : List (String × String)) {ts : List (String × LMonoTy)}
    (hpfx : ∀ p ∈ ts, pfx.isPrefixOf p.1)
    {x : Core.Expression.Ident} {c : TypeName} {inits : List (FieldRef × Expr)} {md : MD}
    {s s₁ s' : CState} {evs : Trace Core.Expression} {rv : List (String × LMonoTy)}
    {cs : List IRCmd}
    (h : EvalIRCmd (Program.unordered Γ).ctx s (.new x c inits md) s₁ evs)
    (hcs : lowerCmd Γ rv (.new x c inits md) = .ok ((newChecks Γ c inits md).map .cmd ++ cs))
    (hx : ¬ pfx.isPrefixOf x.name)
    (hinit : ∀ rd ∈ newFields Γ c, ∀ e, inits.lookup rd.1 = some e →
      ∀ y ty, (y, ty) ∈ (eraseExpr Γ e).freeVars → ¬ pfx.isPrefixOf y.name ∧ y ≠ x)
    (hwf : WellFormedSemanticEval (P := Core.Expression) s.env.factory)
    (hha : HeapApiModel (Program.unordered Γ).ctx s.env.factory)
    (hcl : HeapClosed (Program.unordered Γ).ctx s.env.factory s.heap)
    (hcon : HeapConstrained (Program.unordered Γ).ctx s.env.factory s.heap)
    (hfin : FiniteAlloc s.env.factory s.heap)
    (hsafe : StoreSafe s.env.factory s.heap s.env.store)
    (hs : StateRel Γ ts s s') :
    ∃ s₁' evs', RunsNormally (Program.unordered Γ').ctx s'
        (cs.flatMap (checkedCmd (Program.unordered Γ').ctx vars')) s₁' evs' ∧
      HTrace evs evs' ∧ StateRel Γ ts s₁ s₁' := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  obtain ⟨⟨σ', f'⟩, hp, e', T⟩ := s'
  obtain rfl : f' = s.env.factory := hs.factory
  obtain rfl : e' = s.exn := hs.exn
  obtain ⟨wss, hwss, hcs'⟩ := lowerCmd_new hcs
  obtain rfl := List.append_cancel_left hcs'
  cases h with
  | @new _ _ _ _ _ cd r h₁ h' σin hcd hn hnw hxs hu hov =>
  cases hu with
  | update hold hsome hrest =>
  rename_i uₓ
  have hnw' : NewWrites Γ s.env.factory s.env.store s.heap r inits (listedFields Γ c inits) h₁ h' :=
    listedFields_ctx Γ c inits ▸ newWrites_ctx hnw
  have hn' := hn
  obtain ⟨hfresh, halloc, htag, hexact, -, -⟩ := hn'
  obtain ⟨hh0, -⟩ := allocated_typed hfresh
  obtain ⟨hh1t, hvt⟩ := allocated_typed halloc
  obtain ⟨hh't, hiff⟩ := newWrites_alloc hha hvt hh1t hnw
  obtain ⟨tv, htvt, htve⟩ := apiEval_op (f := s.env.factory) (n := s!"{c}$Tag") (ty := tagTy) rfl
  have htv : apiEval s.env.factory [] (tagConst c) = some tv := htve []
  have hg₁ : AllocGrows s.env.factory s.heap h₁ := allocGrows_newObj hha hn
  have hg : AllocGrows s.env.factory s.heap h' := fun o ho ha => (hiff o ho).2 (hg₁ o ho ha)
  have hxh : x ≠ ident heapVar := ne_heapVar hx
  -- the call of `Heap.new`, on `$heap`
  have hwt : WellTagged (Program.unordered Γ').ctx s.env.factory h' := by
    rw [wellTagged_lowered hrun]
    exact fun o ho ha => wellTagged_newObj hcd hs.wellTagged hn o ho ((hiff o ho).1 ha)
  have hus : SafeRef s.env.factory hp uₓ :=
    (hsafe x uₓ hold).mono fun o ho ha => (hs.outAlloc o ho).mpr ha
  have hss : StoreSafe s.env.factory h' (newExit s.heap tv uₓ r h₁) := by
    intro y w hy
    simp only [newExit, newEntry, bind] at hy
    repeat' split at hy
    all_goals first
      | (cases hy; exact safeRef_of_obj hvt ((hiff _ hvt).2 halloc))
      | (cases hy; exact safeRef_of_isOfTy hh1t (by decide) (by decide) (by decide))
      | (cases hy; exact safeRef_of_isOfTy htvt (by decide) (by decide) (by decide))
      | (cases hy; exact safeRef_of_isOfTy hh0 (by decide) (by decide) (by decide))
      | (cases hy; exact (hsafe x _ hold).mono hg)
      | cases hy
  have hcl' : HeapClosed (Program.unordered Γ').ctx s.env.factory h' :=
    heapClosed_congr (Γ₁ := (Program.unordered Γ).ctx) (Γ₂ := (Program.unordered Γ').ctx) hc.symm
      hk.symm (fun t => (run_elemTys hrun t).1)
      (newWrites_safe hha hvt hh1t hg₁ (heapClosed_newObj hha hn hcl) hnw).1
  have hcon' : HeapConstrained (Program.unordered Γ').ctx s.env.factory h' :=
    (heapConstrained_congr (Γ₁ := (Program.unordered Γ).ctx) (Γ₂ := (Program.unordered Γ').ctx)
      hc.symm hk.symm (run_stateFunctions (Γ' := Γ') hrun).symm).mp
      (heapConstrained_new hha hn hnw hov hcon)
  let σ₃ := bind (bind σ' (ident heapVar) h₁) x r
  have hfin' : FiniteAlloc s.env.factory h' := by
    obtain ⟨os, hos⟩ := finiteAlloc_newObj hfin hn
    exact ⟨os, fun o ho ha => hos o ho ((hiff o ho).1 ha)⟩
  have hcall := newCall_runs (md := md) hrun (σ := σ') (hp := hp) (ex := s.exn) (h' := h') (T := T)
    hs.heap
    (u := uₓ) ((hs.offHeap x hx).trans hold) hxh.symm htv hh0 hvt hh1t hh't
    ⟨fun o ho ha => hg o ho ((hs.outAlloc o ho).mp ha), hwt, hcl', hcon', hfin'⟩ hus hss (by
      obtain ⟨w, ty, hw, hwt, hvt'⟩ := hxs
      exact ⟨w, ty, (hs.offHeap x hx).trans hw, hwt, hvt'⟩)
  have hσ₃h : σ₃ (ident heapVar) = some h₁ := by simp [σ₃, bind, Ne.symm hxh]
  obtain ⟨ev₂, r₂, t₂⟩ := asserts_run (Program.unordered Γ').ctx ⟨σ₃, s.env.factory⟩ h' s.exn
    (heapIdent_ne_none hσ₃h) _ (callPostChecks_heapNew hrun vars' [ident heapVar, x] md rfl)
  have hpre : callPreChecks (Program.unordered Γ').ctx heapNewName [mkFvar heapVar, tagConst c] md =
      [] := by
    simp [callPreChecks, procConstrained_heapNew hrun]
  have r₂' := RunsNormally.cons (EvalIRCmd.call hcall) rfl r₂
  -- the store `σ₃` agrees with the input's after the allocation off the heap's names
  have hσ₃ : ∀ y : Core.Expression.Ident, ¬ pfx.isPrefixOf y.name → σ₃ y = σin y := by
    intro y hy
    have hyx : y ≠ ident heapVar := ne_heapVar hy
    simp only [σ₃, bind]
    by_cases hyx' : y = x
    · subst hyx'; simp [hsome]
    · simp only [hyx', hyx, ↓reduceIte]
      exact (hs.offHeap y hy).trans (hrest y (Ne.symm hyx')).symm
  -- the writes of the fields, over `x`
  obtain ⟨σF, ev₄, r₄, t₄, hFh, hFk⟩ := writes_run hrun hwf.var vars' (hp := h') (ex := s.exn)
      (md := md) (σ' := σ₃) hvt hxh hnw' hwss
      (fun rd' hrd e he => by
        have hfv := hinit rd' (List.mem_filter.mp hrd).1 e he
        refine ⟨fun y ty hy => (hfv y ty hy).1, fun w hw => ?_⟩
        rw [← hw]
        exact LExpr.denoteEval_congr (T := Core.CoreLParams) (M := s.env.factory) _
          fun y ty hy => by
            obtain ⟨hyp, hyx⟩ := hfv y ty hy
            rw [hσ₃ y hyp]
            exact hrest y (Ne.symm hyx))
      (by simp [σ₃, bind, Ne.symm hxh]) (by simp [σ₃, bind]) hh1t
  have hlist : (IRCmd.call [ident heapVar, x] heapNewName [mkFvar heapVar, tagConst c] md ::
      wss.flatten).flatMap (checkedCmd (Program.unordered Γ').ctx vars') =
      (IRCmd.call [ident heapVar, x] heapNewName [mkFvar heapVar, tagConst c] md ::
          (callPostChecks (Program.unordered Γ').ctx vars' [ident heapVar, x] heapNewName md).map
            .cmd) ++
        wss.flatten.flatMap (checkedCmd (Program.unordered Γ').ctx vars') := by
    simp [checkedCmd, hpre]
  refine ⟨⟨⟨σF, s.env.factory⟩, h', s.exn, T⟩, _, hlist ▸ r₂'.append r₄, ?trace, ?rel⟩
  case trace =>
    have hreq : ∀ σ₀ : Store,
        requiresEvents (Program.unordered Γ').ctx heapNew md s.env.factory σ₀ = [] := fun _ => rfl
    have hchk : checkEvents (Program.unordered Γ').ctx
        (entryChecks (Program.unordered Γ').ctx heapNew)
        s.env.factory (heapStore (newEntry s.heap tv uₓ) hp) = [] := by
          rw [entryChecks_heapNew hrun]; rfl
    have te := newEnsures_htrace (hb := h') (h₀ := hp) hrun hha hn htv uₓ
    have hall := (te.append t₂).append t₄
    simpa [hreq, hchk, List.flatMap_append] using hall
  case rel =>
    refine ⟨rfl, fun y hy => ?_, hFh, fun p hp' => ?_, rfl, ⟨hh't, ?_⟩, fun _ _ => .rfl, hs.times⟩
    · show σF y = σin y
      rw [hFk y (ne_heapVar hy)]
      exact hσ₃ y hy
    · show ∃ u, σF (ident p.1) = some u ∧ IsOfTy s.env.factory u (eraseMono Γ p.2)
      obtain ⟨u, hu, hut⟩ := hs.temps p hp'
      have hpx : ident p.1 ≠ x := fun e => hx (by rw [← e]; exact hpfx p hp')
      by_cases hph : ident p.1 = ident heapVar
      · have hu' : u = s.heap := Option.some.inj (hu.symm.trans (hph ▸ hs.heap))
        subst hu'
        refine ⟨h', hph ▸ hFh, ?_⟩
        rw [isOfTy_unique hut hh0]; exact hh't
      · rw [hFk _ hph]
        exact ⟨u, by simp only [bind, hph, ↓reduceIte, hpx, σ₃]; exact hu, hut⟩
    · intro o ho ha
      refine (hwt o ho ha).imp (fun ⟨c', hc', ht⟩ => ⟨c', ?_, ht⟩) id
      rwa [show (Program.unordered Γ').ctx.composites = Γ.composites from hc] at hc'

end -- public section

end Cortex.HeapExplicit
