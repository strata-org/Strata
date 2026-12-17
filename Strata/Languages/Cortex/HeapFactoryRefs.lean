/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapFactory
public import Strata.Languages.Cortex.Interpreter
import all Strata.Languages.Cortex.Interpreter
import all Strata.Languages.Cortex.LowerComposites
import all Strata.Languages.Cortex.LowerCompositesRef
import all Strata.Languages.Cortex.HeapState
import all Strata.Languages.Cortex.HeapFactory
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.Ordering
import all Strata.DL.Lambda.TypeFactory
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.LExprEval
import all Strata.DL.Lambda.LExprType
import Strata.DL.Lambda.FactoryProps
import Strata.DL.Lambda.TypeFactoryTesterProps
import Strata.Languages.Core.InterpreterDomainProps
import Strata.DL.Lambda.LExprEvalFuelProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalCall

/-! # References and constructors denote under the program's factory

`programFactory prog` registers the constructors of every datatype of `prog`. When `prog`
declares the reference datatypes (`Concretized`), the references the interpreter builds
(`compositeRef`, `noObject`) and the nullary constructors of its datatypes denote values
under every factory whose functions are `programFactory prog`.

- `ctor_mem_of_programFactory`: a constructor of a datatype of `prog` is a constructor function
  of the factory, with the constructor's arguments as inputs and the datatype as output.
- `compositeRef_denotes_class`, `compositeRef_denotes_array`: a reference to an object of a
  class or array type of `prog` denotes a value.
- `noObjectDenotes_of`, `nullaryCtorsDenote_of`: the facts `NoObjectDenotes` and
  `NullaryCtorsDenote`.
-/

namespace Cortex

open Lambda Imperative

public section

/-! ### The functions of the program's factory -/

/-- A datatype name not inserted by a fold of insertions keeps its lookup. -/
private theorem foldl_insert_getElem?_of_not_mem (l : List (LDatatype Unit))
    (s : Std.HashMap String (LDatatype Unit)) {k : String} (hk : k ∉ l.map (·.name)) :
    (l.foldl (fun s d => s.insert d.name d) s)[k]? = s[k]? := by
  induction l generalizing s with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hk
    simp only [List.foldl_cons]
    rw [ih _ hk.2, Std.HashMap.getElem?_insert]
    have : (x.name == k) = false := by simpa using fun h => hk.1 h.symm
    simp [this]

/-- A fold of insertions over datatypes with distinct names maps each name to its datatype. -/
private theorem foldl_insert_getElem?_of_mem (l : List (LDatatype Unit))
    (s : Std.HashMap String (LDatatype Unit)) (hnd : (l.map (·.name)).Nodup)
    {d : LDatatype Unit} (hd : d ∈ l) :
    (l.foldl (fun s d => s.insert d.name d) s)[d.name]? = some d := by
  induction l generalizing s with
  | nil => nomatch hd
  | cons x rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    by_cases hr : d ∈ rest
    · exact ih _ hnd.2 hr
    · have hdx : d = x := by
        rcases List.mem_cons.1 hd with h | h
        · exact h
        · exact absurd h hr
      subst hdx
      rw [foldl_insert_getElem?_of_not_mem _ _ hnd.1, Std.HashMap.getElem?_insert_self]

/-- The duplicate check of `checkedDatatypeGroups` succeeds only on distinct names, none of
them in the names seen before. -/
private theorem foldlM_seen_nodup : ∀ (l : List (LDatatype Unit)) (seen : Std.HashSet String)
    (r : Std.HashSet String),
    (l.foldlM (fun seen d =>
        if seen.contains d.name then throw s!"datatype {d.name} is declared twice"
        else pure (seen.insert d.name)) seen : Except String _) = .ok r →
      (l.map (·.name)).Nodup ∧ ∀ d ∈ l, seen.contains d.name = false
  | [], _, _, _ => ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | d :: rest, seen, r, h => by
    by_cases hc : seen.contains d.name = true
    · simp only [List.foldlM_cons, hc, ↓reduceIte, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw, reduceCtorEq] at h
    · simp only [List.foldlM_cons, hc, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure,
        Except.pure] at h
      obtain ⟨hnd, hfresh⟩ := foldlM_seen_nodup rest _ r h
      have hc' : seen.contains d.name = false := by simpa using hc
      refine ⟨List.nodup_cons.2 ⟨fun hm => ?_, hnd⟩, fun d' hd' => ?_⟩
      · obtain ⟨d', hd', hn⟩ := List.mem_map.1 hm
        have := hfresh d' hd'
        simp [Std.HashSet.contains_insert, hn] at this
      · rcases List.mem_cons.1 hd' with rfl | hd'
        · exact hc'
        · have := hfresh d' hd'
          simp only [Std.HashSet.contains_insert, Bool.or_eq_false_iff] at this
          exact this.2

/-- Every datatype of a list `checkedDatatypeGroups` accepts belongs to one of its groups. -/
private theorem mem_checkedDatatypeGroups {dts : List (LDatatype Unit)}
    {gs : List (List (LDatatype Unit))} (h : Ordering.checkedDatatypeGroups dts = .ok gs)
    {dt : LDatatype Unit} (hdt : dt ∈ dts) : ∃ g ∈ gs, dt ∈ g := by
  unfold Ordering.checkedDatatypeGroups at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · rename_i hall
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨g, hg, hdg⟩ := List.any_eq_true.1 (List.all_eq_true.1 hall dt hdt)
    exact ⟨g, hg, List.contains_iff_mem.1 hdg⟩
  · cases h

/-- Adding a factory appends its functions. -/
private theorem toList_addFactory {F G F' : Interp.LFactory} (h : F.addFactory G = .ok F') :
    F'.toArray.toList = F.toArray.toList ++ G.toArray.toList := by
  unfold FactoryG.addFactory FactoryG.tryAddAll at h
  rw [← Array.foldlM_toList] at h
  exact FactoryG.toList_toArray_foldlM_tryPush _ _ _ h

/-- Folding a step that appends each group's generated functions keeps every function and
holds the generated functions of every group. -/
private theorem mem_foldlM_groups (step : Interp.LFactory → List (LDatatype Unit) →
      Except Strata.Message Interp.LFactory)
    (hstep : ∀ F g F', step F g = .ok F' → ∃ G, genBlockFactory (T := Core.CoreLParams) g = .ok G ∧
      F'.toArray.toList = F.toArray.toList ++ G.toArray.toList) :
    ∀ (gs : List (List (LDatatype Unit))) (F F' : Interp.LFactory), gs.foldlM step F = .ok F' →
      (∀ f ∈ F.toArray, f ∈ F'.toArray) ∧
      ∀ g ∈ gs, ∃ G, genBlockFactory (T := Core.CoreLParams) g = .ok G ∧
        ∀ f ∈ G.toArray, f ∈ F'.toArray
  | [], F, F', h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨fun _ hf => hf, fun _ hg => nomatch hg⟩
  | g :: gs, F, F', h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i F1 h1
      obtain ⟨G, hG, hl⟩ := hstep F g F1 h1
      obtain ⟨hkeep, hgs⟩ := mem_foldlM_groups step hstep gs F1 F' h
      have hmem1 : ∀ f, f ∈ F1.toArray ↔ f ∈ F.toArray ∨ f ∈ G.toArray := by
        intro f
        simp only [Array.mem_def, hl, List.mem_append]
      refine ⟨fun f hf => hkeep f ((hmem1 f).2 (.inl hf)), fun g' hg' => ?_⟩
      rcases List.mem_cons.1 hg' with rfl | hg'
      · exact ⟨G, hG, fun f hf => hkeep f ((hmem1 f).2 (.inr hf))⟩
      · exact hgs g' hg'

/-- A constructor of a datatype of `prog` is, under its name, the constructor function
`constrFunc` of every factory whose functions are `programFactory prog`. -/
private theorem constrFunc_of_programFactory {prog : UnorderedProgram} {F : Core.Expression.Factory}
    (hF : Interp.programFactory prog = .ok (InterpLang.rfactory F))
    {dt : LDatatype Unit} (hdt : dt ∈ prog.datatypes) {c : LConstr Unit} (hc : c ∈ dt.constrs) :
    F.factory[c.name.name]? = some (constrFunc (T := Core.CoreLParams) c dt) := by
  change Interp.programFactory prog = .ok F.factory at hF
  unfold Interp.programFactory at hF
  simp only [bind, Except.bind] at hF
  split at hF
  · cases hF
  rename_i F0 _
  split at hF
  · cases hF
  rename_i gs hgs
  split at hF
  · cases hF
  rename_i F1 hF1
  have hgs' : Ordering.checkedDatatypeGroups prog.datatypes = .ok gs := by
    rcases h : Ordering.checkedDatatypeGroups prog.datatypes with _ | gs0
    · simp only [Except.mapError, h, reduceCtorEq] at hgs
    · simp only [Except.mapError, h, Except.ok.injEq] at hgs ⊢
      exact hgs
  obtain ⟨g, hg, hdtg⟩ := mem_checkedDatatypeGroups hgs' hdt
  obtain ⟨-, hall⟩ := mem_foldlM_groups _ (fun F g F' h => by
      split at h
      · cases h
      · rename_i G hG
        exact ⟨G, hG, toList_addFactory h⟩) gs F0 F1 hF1
  obtain ⟨G, hG, hGmem⟩ := hall g hg
  have hmemG : constrFunc (T := Core.CoreLParams) c dt ∈ G.toArray := by
    rw [Array.mem_def, genBlockFactory_toArray_toList hG (List.ne_nil_of_mem hdtg)]
    simp only [List.mem_append, List.mem_flatMap, List.mem_map]
    exact .inl (.inl (.inl (.inr ⟨dt, hdtg, c, hc, rfl⟩)))
  have hmem : constrFunc (T := Core.CoreLParams) c dt ∈ F.factory.toArray := by
    rw [Array.mem_def, toList_addFactory hF, List.mem_append]
    exact .inl (Array.mem_def.1 (hGmem _ hmemG))
  exact FactoryG.getElem?_of_mem_toArray _ _ hmem

/-- **A constructor of a datatype of `prog` is a constructor function of the factory**, with
the constructor's arguments as inputs and the datatype as output, when the datatype has no type
arguments. -/
theorem ctor_mem_of_programFactory {prog : UnorderedProgram} {F : Core.Expression.Factory}
    (hF : Interp.programFactory prog = .ok (InterpLang.rfactory F))
    {dt : LDatatype Unit} (hdt : dt ∈ prog.datatypes) {c : LConstr Unit} (hc : c ∈ dt.constrs)
    (hty : dt.typeArgs = []) :
    ∃ fn, F.factory[c.name.name]? = some fn ∧ fn.isConstr = true ∧ fn.inputs = c.args ∧
      fn.output = tcon dt.name ∧ fn.typeArgs = [] :=
  ⟨_, constrFunc_of_programFactory hF hdt hc, rfl, rfl,
    by simp [constrFunc, dataDefault, data, hty, tcon], hty⟩


/-! ### Constructor terms denote -/

/-- A constructor of the factory, alone, is a value. -/
private theorem isValue_op_of_constr {Fa : Factory Core.CoreLParams} {m : Core.ExpressionMetadata}
    {n : Identifier Unit} {ty : Option LMonoTy} {fn : LFunc Core.CoreLParams}
    (h : Fa[n.name]? = some fn) (hc : fn.isConstr = true) :
    LExpr.isValue Fa (LExpr.op m n ty : Core.Expression.Expr) = true := by
  have hcall : Fa.callOfLFunc (LExpr.op m n ty : Core.Expression.Expr) true =
      some (.op m n ty, [], fn) := by
    have h0 : Nat.ble 0 fn.inputs.length = true := rfl
    simp [FactoryG.callOfLFunc, getLFuncCall, getLFuncCall.go, h, h0]
  rw [LExpr.isValue.eq_def]
  split
  · rename_i heq; cases heq
  · rename_i heq; cases heq
  · rename_i heq; cases heq
  · split
    · rename_i hp
      rw [hcall] at hp
      cases hp
      simp [hc]
    · rename_i hp
      rw [hcall] at hp
      cases hp

/-- A constructor of two inputs applied to two values is a value. -/
private theorem isValue_app2_of_constr {Fa : Factory Core.CoreLParams}
    {m m1 m2 : Core.ExpressionMetadata}
    {n : Identifier Unit} {ty : Option LMonoTy} {fn : LFunc Core.CoreLParams}
    {a1 a2 : Core.Expression.Expr}
    (h : Fa[n.name]? = some fn) (hc : fn.isConstr = true) (hl : fn.inputs.length = 2)
    (h1 : LExpr.isValue Fa a1 = true) (h2 : LExpr.isValue Fa a2 = true) :
    LExpr.isValue Fa (.app m1 (.app m2 (.op m n ty) a1) a2) = true := by
  have hcall : Fa.callOfLFunc (.app m1 (.app m2 (.op m n ty) a1) a2 : Core.Expression.Expr) true =
      some (.op m n ty, [a1, a2], fn) := by
    simp [FactoryG.callOfLFunc, getLFuncCall, getLFuncCall.go, h, hl]
  rw [LExpr.isValue.eq_def]
  split
  · rename_i heq; cases heq
  · rename_i heq; cases heq
  · rename_i heq; cases heq
  · split
    · rename_i hp
      rw [hcall] at hp
      cases hp
      simp [hc, h1, h2]
    · rename_i hp
      rw [hcall] at hp
      cases hp

/-- A value of a Core expression is a value of the Cortex expression that reads only variables
and converts to it. -/
private theorem denotes_cortex_of_core {F : Core.Expression.Factory} {e : Expr}
    {c : Core.Expression.Expr} {v : SemValue} (h : LocExpr.toCore? e = some c)
    (hd : InterpLang.Denotes (P := Core.Expression) F c v) :
    InterpLang.Denotes (P := CortexExpression) F e v := by
  unfold InterpLang.Denotes at hd ⊢
  show (LocExpr.toCore? e).bind _ = some v
  rw [h]
  exact hd

/-- The reference `compositeRefAt a tag`, written as a Core expression. -/
private def cRefAt (a : Int) (tag : TypeName) : Core.Expression.Expr :=
  let tagTy := tcon LowerComposites.typeTagTy
  .app Core.coreLoc
    (.app Core.coreLoc
      (.op Core.coreLoc ⟨LowerComposites.compositeCtor, ()⟩
        (some (.arrow .int (.arrow tagTy (tcon LowerComposites.compositeTy)))))
      (.const Core.valueLoc (.intConst a)))
    (.op Core.coreLoc ⟨LowerComposites.tagCtor tag, ()⟩ (some tagTy))

private theorem compositeRefAt_eq_ofCore (a : Int) (tag : TypeName) :
    compositeRefAt a tag = LocExpr.ofCore (cRefAt a tag) := by
  simp [compositeRefAt, cRefAt, LowerCompositesRef.typedCall, mkApp, LowerCompositesRef.typedOp,
    intLit, LocExpr.ofCore]

/-- The reference `compositeRefAt a tag` denotes a value, at any integer address `a`, when the
factory holds the constructors `$MkComposite(ref : int, typeTag : $TypeTag) : $Composite` and
`tag$TypeTag : $TypeTag`. -/
private theorem compositeRefAt_denotes_of {F : Core.Expression.Factory} {a : Int} {tag : TypeName}
    {fc ft : LFunc Core.CoreLParams}
    (hc : F.factory[LowerComposites.compositeCtor]? = some fc) (hcC : fc.isConstr = true)
    (hci : fc.inputs = LowerComposites.compositeCtorDef.args)
    (hco : fc.output = tcon LowerComposites.compositeTy)
    (ht : F.factory[LowerComposites.tagCtor tag]? = some ft) (htC : ft.isConstr = true)
    (hti : ft.inputs = []) (hto : ft.output = tcon LowerComposites.typeTagTy) :
    ∃ v, InterpLang.Denotes (P := CortexExpression) F (compositeRefAt a tag) v := by
  have hv : LExpr.isValue F.factory (cRefAt a tag) = true :=
    isValue_app2_of_constr hc hcC (by simp [hci, LowerComposites.compositeCtorDef])
      (isValue_const_true ..) (isValue_op_of_constr ht htC)
  have htc : (cRefAt a tag).typeCheckWith F.factory [] =
      some (tcon LowerComposites.compositeTy) := by
    simp [LExpr.typeCheckWith, cRefAt, LExpr.opsConsistent, LConst.ctorsIn, hc, hco, hci,
      LowerComposites.compositeCtorDef, ht, hto, hti, LMonoTy.mkArrow'_cons, LMonoTy.mkArrow'_nil,
      LExpr.typeCheck_app_eqn, LExpr.typeCheck_op_some, LExpr.typeCheck_const, tcon,
      LMonoTy.matchSubst, LMonoTy.matchBindings, LMonoTys.matchBindings, LMonoTy.subst,
      LConst.wt, LConst.ty, LMonoTy.int, LMonoTy.isArrow, LMonoTy.arrow, guard]
  obtain ⟨v, hd, -⟩ := Core.denote_of_isValue_typeCheckWith hv htc (by decide)
  exact ⟨v, denotes_cortex_of_core (by rw [compositeRefAt_eq_ofCore]; exact LocExpr.toCore?_ofCore _) hd⟩

/-- A nullary constructor `n : T` of the factory, annotated with its type, denotes a value. -/
private theorem nullaryOp_denotes_of {F : Core.Expression.Factory} {n T : String}
    {fn : LFunc Core.CoreLParams} (h : F.factory[n]? = some fn) (hc : fn.isConstr = true)
    (hi : fn.inputs = []) (ho : fn.output = tcon T) :
    ∃ v, InterpLang.Denotes (P := CortexExpression) F (LowerCompositesRef.typedOp n (tcon T)) v := by
  let c : Core.Expression.Expr := .op Core.coreLoc ⟨n, ()⟩ (some (tcon T))
  have hcore : LowerCompositesRef.typedOp n (tcon T) = LocExpr.ofCore c := by
    simp [LowerCompositesRef.typedOp, c, LocExpr.ofCore]
  have hv : LExpr.isValue F.factory c = true := isValue_op_of_constr h hc
  have htc : c.typeCheckWith F.factory [] = some (tcon T) := by
    simp [LExpr.typeCheckWith, LExpr.opsConsistent, c, h, hi, ho, tcon,
      LMonoTy.matchSubst, LMonoTy.matchBindings, LMonoTys.matchBindings, LMonoTy.subst]
  obtain ⟨v, hd, -⟩ := Core.denote_of_isValue_typeCheckWith hv htc
    (LMonoTy.IsGround.of_freeVars_eq_nil (by simp [tcon, LMonoTy.freeVars, LMonoTys.freeVars]))
  exact ⟨v, denotes_cortex_of_core (by rw [hcore]; exact LocExpr.toCore?_ofCore _) hd⟩

/-! ### The facts about the program's factory -/

section Facts

variable {prog : UnorderedProgram} {F : Core.Expression.Factory}

/-- The constructor `$MkComposite(ref : int, typeTag : $TypeTag) : $Composite` of a concretized
program is a constructor of the factory. -/
private theorem compositeCtor_of (hconc : Concretized prog)
    (hF : Interp.programFactory prog = .ok (InterpLang.rfactory F)) :
    ∃ fc, F.factory[LowerComposites.compositeCtor]? = some fc ∧ fc.isConstr = true ∧
      fc.inputs = LowerComposites.compositeCtorDef.args ∧
      fc.output = tcon LowerComposites.compositeTy := by
  obtain ⟨dt, hdt, hn, hty, hctor⟩ := hconc.composite
  obtain ⟨fn, hfn, hc, hi, ho, -⟩ := ctor_mem_of_programFactory hF hdt hctor hty
  exact ⟨fn, hfn, hc, hi, hn ▸ ho⟩

/-- **A reference to an object of a class of `prog` denotes a value** under `F`. It assumes that
`prog` declares the datatypes of references (`Concretized prog`), that `F` is the factory
`programFactory prog` builds (`hF`), and that `c` is a class of `prog` (`hcd`). -/
theorem compositeRef_denotes_class (hconc : Concretized prog)
    (hF : Interp.programFactory prog = .ok (InterpLang.rfactory F)) {a : Nat} {c : TypeName}
    {cd : CompositeDecl} (hcd : prog.findComposite? c = some cd) :
    ∃ v, InterpLang.Denotes (P := CortexExpression) F (compositeRef a c) v := by
  obtain ⟨fc, hfc, hcC, hci, hco⟩ := compositeCtor_of hconc hF
  obtain ⟨dt, hdt, hn, hty, htag⟩ := hconc.tagClass c cd hcd
  obtain ⟨ft, hft, htC, hti, hto, -⟩ := ctor_mem_of_programFactory hF hdt htag hty
  exact compositeRefAt_denotes_of hfc hcC hci hco hft htC hti (hn ▸ hto)

/-- **A reference to an object of an array type of `prog` denotes a value** under `F`. It assumes
that `prog` declares the datatypes of references (`Concretized prog`), that `F` is the factory
`programFactory prog` builds (`hF`), and that `arrayTy t` is an array type of `prog` (`ht`). -/
theorem compositeRef_denotes_array (hconc : Concretized prog)
    (hF : Interp.programFactory prog = .ok (InterpLang.rfactory F)) {a : Nat} {t : LMonoTy}
    (ht : arrayTy t ∈ LowerComposites.arrayTypes prog) :
    ∃ v, InterpLang.Denotes (P := CortexExpression) F
      (compositeRef a (LowerComposites.arrayTag (arrayTy t))) v := by
  obtain ⟨fc, hfc, hcC, hci, hco⟩ := compositeCtor_of hconc hF
  obtain ⟨dt, hdt, hn, hty, htag⟩ := hconc.tagArray t ht
  obtain ⟨ft, hft, htC, hti, hto, -⟩ := ctor_mem_of_programFactory hF hdt htag hty
  exact compositeRefAt_denotes_of hfc hcC hci hco hft htC hti (hn ▸ hto)

/-- **`noObject` denotes a value** under the factory of a concretized program. -/
theorem noObjectDenotes_of (hconc : Concretized prog)
    (hF : Interp.programFactory prog = .ok (InterpLang.rfactory F)) : NoObjectDenotes F := by
  obtain ⟨fc, hfc, hcC, hci, hco⟩ := compositeCtor_of hconc hF
  obtain ⟨dt, hdt, hn, hty, htag⟩ := hconc.tagNoObject
  obtain ⟨ft, hft, htC, hti, hto, -⟩ := ctor_mem_of_programFactory hF hdt htag hty
  exact compositeRefAt_denotes_of hfc hcC hci hco hft htC hti (hn ▸ hto)

/-- **Every nullary constructor of a datatype of `prog` without type arguments denotes a
value** under the program's factory. -/
theorem nullaryCtorsDenote_of
    (hF : Interp.programFactory prog = .ok (InterpLang.rfactory F)) :
    NullaryCtorsDenote prog F := by
  intro dt hdt c hc hty hargs
  obtain ⟨fn, hfn, hC, hi, ho, -⟩ := ctor_mem_of_programFactory hF hdt hc hty
  exact nullaryOp_denotes_of hfn hC (hi.trans hargs) ho

end Facts

end -- public section

end Cortex
