/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.TypeFactory
public import Strata.DL.Lambda.Denote.LExprDenote
public import Strata.Util.ListUtils
import all Strata.DL.Lambda.TypeFactory
import all Strata.DL.Lambda.LTy
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.Denote.LExprDenote
import Strata.DL.Lambda.LTyUnifyProps
import Strata.DL.Lambda.LTyMatchProps
import Strata.DL.Lambda.TypeFactoryProps
import Strata.DL.Lambda.FactoryProps
import Strata.DL.Lambda.OperationalSemanticsProps
import Strata.DL.Lambda.Denote.LExprAnnotated
import all Strata.DL.Lambda.Denote.LExprDenoteSubst
import Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Lambda.LExprWFProps
import Strata.Util.ListMapProps
import Strata.Util.ListUtilsProps

/-! # The generated eliminator at a constructor

The evaluator of a generated eliminator (`elimConcreteEval`) annotates the recursive calls it
builds with their eliminator's type at the instance of the evaluated call. This file proves
that its results are then well typed, so the soundness obligation on the evaluator
(`LFunc.InterpConsistentEval`) determines the eliminator's interpretation at every
constructor, fields of a datatype of the block included, and with it the meaning of the
generated testers.

Main theorems:

* `elimRecCall_hasType`, `elimConcreteEval_hasType`: called at an instance of the
  eliminator's type on a constructor application and case functions typed at that instance,
  the evaluator's recursive calls and result (`elimConcreteEval_isSome`) are well typed.
* `elimConcreteEval_ctor_interp`: in a model consistent with the evaluator, the eliminator
  applied to a constructor application and case functions equals the denotation of the
  constructor's case applied to the constructor's arguments and the recursive calls.
* `elimConcreteEval_ctor_interp_const`: when that case is a constant function to a Boolean,
  the eliminator's value is the constant.
* `testerFuncBody_eq`, `elimInstTy_elimBoolSubst`, `testerCases_hasType`,
  `testerCases_getElem?`: a generated tester's body is the eliminator at the instance
  `elimBoolSubst` (all result types `bool`) applied to the input and to constant case functions
  typed at that instance.

Assumptions on the block, all ensured by type checking it: no datatype is named `arrow`
(`NoArrowDatatype`) and constructor names are distinct (`ConstrNamesUnique`). For the testers,
`ElimRetTyVarsFresh` (implied by `elimRetTyVarsFresh_of`) says that the eliminators' result type
variables occur in no type parameter or field type, so that `elimBoolSubst` fixes them.

These facts are kept apart from `TypeFactoryProps`, which many typing proofs import, because they
need the denotational semantics, the facts on type matching and the typing of annotated terms,
none of which that file imports.
-/

namespace Lambda

public section

/-! ## Types -/

section Types

variable {IDMeta : Type}

/-- No datatype of `block` is named like the type of functions. -/
@[expose] def NoArrowDatatype (block : MutualDatatype IDMeta) : Prop :=
  ∀ d ∈ block, d.name ≠ "arrow"

/-- **Matching a type against an instance of it succeeds**, with a substitution that gives
    the pattern the same instance. -/
private theorem LMonoTy.matchSubst_subst_complete (pat : LMonoTy) (σ : Subst) :
    ∃ S, pat.matchSubst (pat.subst σ) = some S ∧ pat.subst S = pat.subst σ := by
  have hS : ∀ a t, (Strata.Util.HMap.empty : SubstOne).find? a = some t →
      t = LMonoTy.subst σ (.ftvar a) := by
    intro a t ht
    rw [Strata.Util.HMap.find?_empty] at ht
    cases ht
  obtain ⟨S', hm, _, _, _⟩ :=
    LMonoTy.matchTy?_subst_complete pat.freeVars σ pat (fun _ hx => hx) _ hS
  obtain ⟨S, hS, _⟩ := (LMonoTy.matchTy?_agrees_matchSubst pat (pat.subst σ)).2 S' hm
  exact ⟨S, hS, LMonoTy.matchSubst_sound hS⟩

/-- The argument types of a function type. -/
private theorem getArrowArgs_arrow (t1 t2 : LMonoTy) :
    (LMonoTy.tcons "arrow" [t1, t2]).getArrowArgs = t1 :: t2.getArrowArgs := by
  rw [LMonoTy.getArrowArgs.eq_def]
  simp

/-- `genRecTy` on a function type that is no datatype of the block. -/
private theorem genRecTy_arrow {block : MutualDatatype IDMeta} {retTyVars : List TyIdentifier}
    {t1 t2 : LMonoTy}
    (h : block.findIdx? (fun d => LMonoTy.tcons "arrow" [t1, t2] == dataDefault d) = none) :
    genRecTy block retTyVars (.tcons "arrow" [t1, t2]) =
      (genRecTy block retTyVars t2).map (fun r => .tcons "arrow" [t1, r]) := by
  rw [genRecTy.eq_def block retTyVars (.tcons "arrow" [t1, t2]), h]
  simp [LMonoTy.arrow]

/-- A datatype not named `arrow` is not a function type. -/
private theorem dataDefault_ne_arrow {d : LDatatype IDMeta} (h : d.name ≠ "arrow") (t1 t2 : LMonoTy) :
    dataDefault d ≠ LMonoTy.arrow t1 t2 := by
  intro heq
  simp only [dataDefault, data, LMonoTy.arrow, LMonoTy.tcons.injEq] at heq
  exact h heq.1

/-- A datatype not named `arrow` has no argument types. -/
private theorem getArrowArgs_dataDefault {d : LDatatype IDMeta} (h : d.name ≠ "arrow") :
    (dataDefault d).getArrowArgs = [] := by
  unfold LMonoTy.getArrowArgs
  split
  · rename_i t1 t2 heq; exact absurd heq (dataDefault_ne_arrow h t1 t2)
  · rfl

/-- A datatype of the block has a first position with its type. -/
private theorem findIdx?_dataDefault_self {block : MutualDatatype IDMeta} {d : LDatatype IDMeta}
    (hmem : d ∈ block) :
    ∃ j, block.findIdx? (dataDefault d == dataDefault ·) = some j := by
  apply Option.isSome_iff_exists.mp
  rw [List.findIdx?_isSome, List.any_eq_true]
  exact ⟨d, hmem, by simp⟩

/-- **The shape of a recursive field type**: a field type that `findRecTy` resolves to the
    datatype `d` is `d` under arrows from its argument types, and `genRecTy` replaces `d` by
    the result type variable of `d`'s position in the block. -/
private theorem findRecTy_spec {block : MutualDatatype IDMeta} (hna : NoArrowDatatype block) :
    ∀ (ty : LMonoTy) (d : LDatatype IDMeta), findRecTy block ty = some d →
      d ∈ block ∧ ty = LMonoTy.mkArrow' (dataDefault d) ty.getArrowArgs ∧
      ∀ retTyVars, genRecTy block retTyVars ty =
        (block.findIdx? (dataDefault d == dataDefault ·)).bind fun j =>
          retTyVars[j]?.map fun β => LMonoTy.mkArrow' (.ftvar β) ty.getArrowArgs
  | .ftvar x, d, h => by
    simp only [findRecTy, List.find?_eq_some_iff_append, beq_iff_eq] at h
    obtain ⟨heq, _⟩ := h
    simp [dataDefault, data] at heq
  | .bitvec n, d, h => by
    simp only [findRecTy, List.find?_eq_some_iff_append, beq_iff_eq] at h
    obtain ⟨heq, _⟩ := h
    simp [dataDefault, data] at heq
  | .tcons name args, d, h => by
    rw [findRecTy.eq_def] at h
    split at h
    · rename_i t1 t2 heq
      rw [heq]
      obtain ⟨hmem, heq2, hgen⟩ := findRecTy_spec hna t2 d h
      have hnone : block.findIdx? (fun d' => LMonoTy.tcons "arrow" [t1, t2] == dataDefault d')
          = none := by
        rw [List.findIdx?_eq_none_iff]
        intro d' hd'
        have hne := dataDefault_ne_arrow (hna d' hd') t1 t2
        simp only [LMonoTy.arrow] at hne
        simp [Ne.symm hne]
      refine ⟨hmem, ?_, ?_⟩
      · show LMonoTy.tcons "arrow" [t1, t2] = _
        rw [getArrowArgs_arrow, LMonoTy.mkArrow'_cons, ← heq2]; rfl
      · intro retTyVars
        show genRecTy block retTyVars (.tcons "arrow" [t1, t2]) = _
        rw [genRecTy_arrow hnone, hgen retTyVars]
        simp only [getArrowArgs_arrow, LMonoTy.mkArrow'_cons]
        cases (block.findIdx? (dataDefault d == dataDefault ·)) with
        | none => rfl
        | some j =>
          simp only [Option.bind_some]
          cases retTyVars[j]? <;> rfl
    · have hmem := List.mem_of_find?_eq_some h
      have hx : LMonoTy.tcons name args = dataDefault d := by simpa using List.find?_some h
      have hargs : (LMonoTy.tcons name args).getArrowArgs = [] := by
        rw [hx]; exact getArrowArgs_dataDefault (hna d hmem)
      refine ⟨hmem, ?_, ?_⟩
      · rw [hargs, LMonoTy.mkArrow'_nil, hx]
      · intro retTyVars
        rw [hargs, hx]
        obtain ⟨j, hj⟩ := findIdx?_dataDefault_self hmem
        rw [genRecTy.eq_def, hj]
        simp only [Option.bind_some, LMonoTy.mkArrow'_nil]
termination_by ty => sizeOf ty
decreasing_by
  all_goals simp_wf
  all_goals
    rename_i heq _
    have hs := congrArg sizeOf heq
    simp only [LMonoTy.tcons.sizeOf_spec, List.cons.sizeOf_spec,
      List.nil.sizeOf_spec] at hs
    omega

/-- A field type that is not recursive (`findRecTy` gives no datatype) has no recursive
    argument type in the eliminator's cases. -/
private theorem genRecTy_eq_none {block : MutualDatatype IDMeta} (hna : NoArrowDatatype block)
    (retTyVars : List TyIdentifier) :
    ∀ ty : LMonoTy, findRecTy block ty = none → genRecTy block retTyVars ty = none
  | .ftvar x, _ => by
    rw [genRecTy.eq_def]
    have : block.findIdx? (fun d => LMonoTy.ftvar x == dataDefault d) = none := by
      rw [List.findIdx?_eq_none_iff]; intro d _; simp [dataDefault, data]
    rw [this]
  | .bitvec n, _ => by
    rw [genRecTy.eq_def]
    have : block.findIdx? (fun d => LMonoTy.bitvec n == dataDefault d) = none := by
      rw [List.findIdx?_eq_none_iff]; intro d _; simp [dataDefault, data]
    rw [this]
  | .tcons name args, h => by
    rw [findRecTy.eq_def] at h
    split at h
    · rename_i t1 t2 heq
      rw [heq]
      have hnone : block.findIdx? (fun d' => LMonoTy.tcons "arrow" [t1, t2] == dataDefault d')
          = none := by
        rw [List.findIdx?_eq_none_iff]
        intro d' hd'
        have hne := dataDefault_ne_arrow (hna d' hd') t1 t2
        simp only [LMonoTy.arrow] at hne
        simp [Ne.symm hne]
      show genRecTy block retTyVars (.tcons "arrow" [t1, t2]) = _
      rw [genRecTy_arrow hnone, genRecTy_eq_none hna retTyVars t2 h]
      rfl
    · have hidx : block.findIdx? (fun d => LMonoTy.tcons name args == dataDefault d) = none := by
        rw [List.findIdx?_eq_none_iff]
        intro d hd
        rw [List.find?_eq_none] at h
        simpa using h d hd
      rw [genRecTy.eq_def, hidx]
      simp only
termination_by ty => sizeOf ty
decreasing_by
  all_goals simp_wf
  all_goals
    rename_i heq _
    have hs := congrArg sizeOf heq
    simp only [LMonoTy.tcons.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at hs
    omega

/-- In the flattening of `l.mapIdx f`, the entry `ci` of the list `f i a` of the element `a` at
    position `i` comes after the entries of the lists of the elements before `i`. -/
private theorem flatten_mapIdx_getElem? {α β : Type} :
    ∀ (l : List α) (f : Nat → α → List β) (i : Nat) (a : α) (ci : Nat) (b : β),
      l[i]? = some a → (f i a)[ci]? = some b →
      ((l.mapIdx f).flatten)[(((l.take i).mapIdx f).map List.length).sum + ci]? = some b
  | [], _, _, _, _, _, h, _ => by simp at h
  | x :: xs, f, 0, a, ci, b, h, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.take_zero, List.mapIdx_nil, List.map_nil, List.sum_nil, Nat.zero_add,
      List.mapIdx_cons, List.flatten_cons]
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).1]
    exact hb
  | x :: xs, f, i + 1, a, ci, b, h, hb => by
    simp only [List.getElem?_cons_succ] at h
    have ih := flatten_mapIdx_getElem? xs (fun j => f (j + 1)) i a ci b h hb
    simp only [List.take_succ_cons, List.mapIdx_cons, List.flatten_cons, List.map_cons,
      List.sum_cons, Nat.add_assoc]
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact ih

/-- The constructor at position `ci` of the `i`th datatype of `block` is at position
    `blockConstrIdx block i ci` of the block's constructors. -/
theorem blockConstrs_getElem? {block : MutualDatatype IDMeta} {i ci : Nat}
    {d : LDatatype IDMeta} {c : LConstr IDMeta} (hi : block[i]? = some d)
    (hci : d.constrs[ci]? = some c) :
    (blockConstrs block)[blockConstrIdx block i ci]? = some (i, c) := by
  have h := flatten_mapIdx_getElem? block (fun dtIdx d => d.constrs.map (dtIdx, ·)) i d ci (i, c)
    hi (by simp [hci])
  rw [← List.length_flatten] at h
  have hlen := length_blockConstrs (block.take i)
  simp only [blockConstrs] at hlen
  rw [hlen] at h
  exact h

/-- The eliminators take one case function per constructor of the block. -/
private theorem elimCaseTypes_length (block : MutualDatatype IDMeta) :
    (elimCaseTypes block).length = blockConstrCount block := by
  rw [elimCaseTypes, List.length_map, length_blockConstrs]

/-- Each datatype of the block has a result type variable. -/
private theorem lt_length_elimRetTyVars {block : MutualDatatype IDMeta} {i : Nat}
    (h : i < block.length) :
    i < (elimRetTyVars block).length := by
  rw [elimRetTyVars_length]; exact h

/-- The type of the case function of a constructor: from the constructor's field types and
    the recursive argument types of its recursive fields to the result type variable of its
    datatype. -/
private theorem elimTy_eq (block : MutualDatatype IDMeta) (retTyVars : List TyIdentifier) (i : Nat)
    (c : LConstr IDMeta) :
    elimTy block retTyVars i c =
      LMonoTy.mkArrow' (.ftvar (retTyVars[i]?.getD ""))
        (c.args.map Prod.snd ++ c.args.filterMap fun a => genRecTy block retTyVars a.2) := by
  have hout : (retTyVars[i]?.map LMonoTy.ftvar).getD (.ftvar "") =
      LMonoTy.ftvar (retTyVars[i]?.getD "") := by
    cases retTyVars[i]? <;> rfl
  unfold elimTy
  split
  · rename_i h; simp [h, hout]
  · rw [hout]

/-- The substitution of an eliminator call annotated with an instance of its type gives the
    eliminator's type the same instance. -/
private theorem elimCallSubst_instance {block : MutualDatatype IDMeta} {i : Nat} {d : LDatatype IDMeta}
    (hi : block[i]? = some d) (σ : Subst) :
    ∃ S, elimCallSubst block (some ((elimFuncTy block i d).subst σ)) i = some S ∧
      (elimFuncTy block i d).subst S = (elimFuncTy block i d).subst σ := by
  obtain ⟨S, hS, hSeq⟩ := LMonoTy.matchSubst_subst_complete (elimFuncTy block i d) σ
  exact ⟨S, by simp [elimCallSubst, hi, hS], hSeq⟩

/-- Two substitutions giving the eliminator's type the same instance agree on its result type
    and on every case type. -/
private theorem elimFuncTy_subst_eq {block : MutualDatatype IDMeta} {i : Nat} {d : LDatatype IDMeta}
    {S σ : Subst} (h : (elimFuncTy block i d).subst S = (elimFuncTy block i d).subst σ) :
    (LMonoTy.ftvar ((elimRetTyVars block)[i]?.getD "")).subst S =
        (LMonoTy.ftvar ((elimRetTyVars block)[i]?.getD "")).subst σ ∧
      (elimCaseTypes block).map (LMonoTy.subst S) = (elimCaseTypes block).map (LMonoTy.subst σ) := by
  simp only [elimFuncTy, subst_mkArrow', List.map_cons] at h
  obtain ⟨hout, hins⟩ := LMonoTy.mkArrow'_injective (by simp) h
  exact ⟨hout, (List.cons.inj hins).2⟩

end Types

/-! ## Recognizing a constructor application -/

section MatchConstr

variable {T : LExprParams}

/-- `(a, j)` is in `l` zipped with its positions exactly when `a` is at position `j` of `l`. -/
private theorem mem_zip_range_iff {α : Type} {l : List α} {a : α} {j : Nat} :
    (a, j) ∈ l.zip (List.range l.length) ↔ l[j]? = some a := by
  rw [List.range_eq_range', ← List.zipIdx_eq_zip_range', List.mem_zipIdx_iff_getElem?]

/-- When the search for the first constructor of `l` whose name `x` applies finds `(c, i, a)`,
    `(c, i)` is in `l` and `x` is `c` applied to `a`. -/
private theorem foldr_matchOp_spec [BEq T.Identifier] (x : LExpr T.mono)
    (l : List (LConstr T.IDMeta × Nat)) :
    ∀ c i a, List.foldr (fun (c, i) acc =>
        match LExpr.matchOp x c.name with
        | .some args => .some (c, i, args)
        | .none => acc) .none l = some (c, i, a) →
      (c, i) ∈ l ∧ LExpr.matchOp x c.name = some a := by
  induction l with
  | nil => intro c i a hfold; exact absurd hfold (by simp)
  | cons p rest ih =>
    obtain ⟨c₀, i₀⟩ := p
    intro c i a hfold
    simp only [List.foldr_cons] at hfold
    cases hm : LExpr.matchOp x c₀.name with
    | none =>
      rw [hm] at hfold
      obtain ⟨hmem, hmo⟩ := ih c i a hfold
      exact ⟨List.mem_cons_of_mem _ hmem, hmo⟩
    | some args =>
      rw [hm] at hfold
      simp only [Option.some.injEq, Prod.mk.injEq] at hfold
      obtain ⟨rfl, rfl, rfl⟩ := hfold
      exact ⟨List.mem_cons_self, hm⟩

/-- `l.findSome? f` is `some v` when `f` gives `v` on some element of `l`, and `none` or `v` on
    every element. -/
private theorem findSome?_eq_of {α β : Type} {f : α → Option β} {v : β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = none ∨ f a = some v) → (∃ a ∈ l, f a = some v) →
      l.findSome? f = some v
  | [], _, ⟨_, ha, _⟩ => by cases ha
  | a :: l, hall, hex => by
    rw [List.findSome?_cons]
    rcases hall a List.mem_cons_self with h | h
    · rw [h]
      obtain ⟨b, hb, hfb⟩ := hex
      rcases List.mem_cons.mp hb with rfl | hb'
      · rw [h] at hfb; cases hfb
      · exact findSome?_eq_of (fun a' ha' => hall a' (List.mem_cons_of_mem _ ha')) ⟨b, hb', hfb⟩
    · rw [h]

/-- What `matchConstr` returns: the position of the constructor in the block, the constructor,
    the arguments of the application, and those of them whose field type is recursive. -/
private theorem matchConstr_spec [BEq T.Identifier] {block : MutualDatatype T.IDMeta}
    {x : LExpr T.mono} {i ci : Nat} {c : LConstr T.IDMeta} {as : List (LExpr T.mono)}
    {recs : List (LExpr T.mono × LMonoTy)}
    (h : matchConstr block x = some (i, ci, c, as, recs)) :
    ∃ d, block[i]? = some d ∧ d.constrs[ci]? = some c ∧
      recs = (as.zip (c.args.map Prod.snd)).filter (fun p => isRecTy block p.2) ∧
      LExpr.matchOp x c.name = some as := by
  simp only [matchConstr] at h
  obtain ⟨_, ⟨d, j⟩, _, hl, hf, _⟩ := List.findSome?_eq_some_iff.mp h
  have hmem : (d, j) ∈ block.zip (List.range block.length) := by
    rw [hl]; exact List.mem_append_right _ List.mem_cons_self
  simp only [Option.map_eq_some_iff] at hf
  obtain ⟨⟨c', ci', as'⟩, hv, heq⟩ := hf
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
  simp only [datatypeGetConstr] at hv
  obtain ⟨hcmem, hmo⟩ := foldr_matchOp_spec x _ _ _ _ hv
  exact ⟨d, mem_zip_range_iff.mp hmem, mem_zip_range_iff.mp hcmem, rfl, hmo⟩

/-- The eliminator's evaluator returns a result on every constructor application with one case
    function per constructor of the block. -/
private theorem elimConcreteEval_isSome [BEq T.Identifier] [Inhabited T.IDMeta]
    {block : MutualDatatype T.IDMeta} (m md : T.Metadata) (opTy : Option LMonoTy)
    {x : LExpr T.mono} {cases : List (LExpr T.mono)} {i ci : Nat} {c : LConstr T.IDMeta}
    {as : List (LExpr T.mono)} {recs : List (LExpr T.mono × LMonoTy)}
    (hmc : matchConstr block x = some (i, ci, c, as, recs))
    (hlen : cases.length = blockConstrCount block)
    {f : LExpr T.mono} (hf : cases[blockConstrIdx block i ci]? = some f) :
    elimConcreteEval block i m md opTy (x :: cases) =
      some (f.mkApp m (as ++ recs.filterMap (fun (r, rty) =>
        elimRecCall block r rty cases (elimCallSubst block opTy i) m))) := by
  simp only [elimConcreteEval, List.length_cons, hlen, bne_self_eq_false, Bool.false_eq_true,
    ite_false, hmc, hf, Option.bind_some]

/-- The constructors of `block` have distinct names: two constructors with the same name are at
    the same position. -/
@[expose] def ConstrNamesUnique (block : MutualDatatype T.IDMeta) : Prop :=
  ∀ (i j : Nat) (di dj : LDatatype T.IDMeta) (ci cj : Nat) (c₁ c₂ : LConstr T.IDMeta),
    block[i]? = some di → di.constrs[ci]? = some c₁ → block[j]? = some dj →
    dj.constrs[cj]? = some c₂ → c₁.name = c₂.name → i = j ∧ ci = cj

/-- When the search for the first constructor of `l` whose name `x` applies finds none, `x` is
    an application of no constructor of `l`. -/
private theorem foldr_matchOp_none [BEq T.Identifier] (x : LExpr T.mono)
    (l : List (LConstr T.IDMeta × Nat)) :
    List.foldr (fun (c, i) acc =>
        match LExpr.matchOp x c.name with
        | .some args => .some (c, i, args)
        | .none => acc) .none l = none →
      ∀ p ∈ l, LExpr.matchOp x p.1.name = none := by
  induction l with
  | nil => intro _ p hp; cases hp
  | cons q rest ih =>
    obtain ⟨c₀, i₀⟩ := q
    intro hfold p hp
    simp only [List.foldr_cons] at hfold
    cases hm : LExpr.matchOp x c₀.name with
    | some args => rw [hm] at hfold; cases hfold
    | none =>
      rw [hm] at hfold
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hm
      · exact ih hfold p hp'

/-- `matchOp` on an operator application recognizes the operator's name. -/
private theorem matchOp_mkApp_op [DecidableEq T.IDMeta] (mo mc : T.Metadata) (n : T.Identifier)
    (τ : Option LMonoTy) (ys : List (LExpr T.mono)) (n' : T.Identifier) :
    LExpr.matchOp ((LExpr.op mo n τ).mkApp mc ys) n' = if n' = n then some ys else none := by
  simp only [LExpr.matchOp, getLFuncCall_mkApp_op, beq_iff_eq]

/-- **Recognizing a constructor application**: on the constructor `c` of the block applied to
    `ys`, `matchConstr` gives `c`'s position, `ys`, and the arguments at recursive fields. -/
private theorem matchConstr_ctorApp [DecidableEq T.IDMeta] {block : MutualDatatype T.IDMeta}
    (hu : ConstrNamesUnique block) {i ci : Nat} {d : LDatatype T.IDMeta} {c : LConstr T.IDMeta}
    (hi : block[i]? = some d) (hci : d.constrs[ci]? = some c) (mo mc : T.Metadata)
    (τ : Option LMonoTy) (ys : List (LExpr T.mono)) :
    matchConstr block ((LExpr.op mo c.name τ).mkApp mc ys) =
      some (i, ci, c, ys, (ys.zip (c.args.map Prod.snd)).filter (fun p => isRecTy block p.2)) := by
  let x := (LExpr.op mo c.name τ).mkApp mc ys
  -- Every datatype of the block other than `d` has no constructor named `c.name`, and in `d`
  -- the first one is `c`.
  have hgc : ∀ j dj, block[j]? = some dj →
      datatypeGetConstr dj x = if j = i then some (c, ci, ys) else none := by
    intro j dj hj
    cases hr : datatypeGetConstr dj x with
    | some v =>
      obtain ⟨c', k, args⟩ := v
      simp only [datatypeGetConstr] at hr
      obtain ⟨hmem, hmo⟩ := foldr_matchOp_spec x _ _ _ _ hr
      have hk := mem_zip_range_iff.mp hmem
      rw [matchOp_mkApp_op] at hmo
      split at hmo
      · rename_i hname
        simp only [Option.some.injEq] at hmo
        obtain ⟨rfl, rfl⟩ := hu j i dj d k ci c' c hj hk hi hci hname
        rw [hi] at hj; cases hj
        rw [hci] at hk; cases hk
        simp [hmo]
      · cases hmo
    | none =>
      split
      · rename_i hji
        subst hji
        rw [hi] at hj; cases hj
        simp only [datatypeGetConstr] at hr
        have := foldr_matchOp_none x _ hr (c, ci) (mem_zip_range_iff.mpr hci)
        simp [x, matchOp_mkApp_op] at this
      · rfl
  simp only [matchConstr]
  apply findSome?_eq_of
  · intro p hp
    obtain ⟨dj, j⟩ := p
    have hj := mem_zip_range_iff.mp hp
    rw [hgc j dj hj]
    split
    · rename_i hji; subst hji; rw [hi] at hj; cases hj; simp
    · simp
  · exact ⟨(d, i), mem_zip_range_iff.mpr hi, by rw [hgc i d hi]; simp⟩

end MatchConstr

/-! ## Typing of applications, abstractions and recursive calls -/

section Typing

variable {T : LExprParams}

/-- An application of a function to arguments typed at its argument types has its result
    type. -/
theorem HasTypeA_mkApp {Δ : List LMonoTy} (m : T.Metadata) :
    ∀ {f : LExpr T.mono} {args : List (LExpr T.mono)} {tys : List LMonoTy} {τ : LMonoTy},
      LExpr.HasTypeA Δ f (LMonoTy.mkArrow' τ tys) → List.Rel₂ (LExpr.HasTypeA Δ) args tys →
      LExpr.HasTypeA Δ (f.mkApp m args) τ
  | _, [], [], _, hf, .nil => by simpa [LExpr.mkApp] using hf
  | _, _ :: _, _ :: _, _, hf, .cons ha hrest => by
    simp only [LExpr.mkApp]
    exact HasTypeA_mkApp m (.app hf ha) hrest

/-- An iterated abstraction over `tys` of a body typed under them has the arrow type from
    `tys`. -/
private theorem HasTypeA_absMulti (m : T.Metadata) :
    ∀ {tys : List LMonoTy} {Δ : List LMonoTy} {body : LExpr T.mono} {τ : LMonoTy},
      LExpr.HasTypeA (tys.reverse ++ Δ) body τ →
      LExpr.HasTypeA Δ (LExpr.absMulti m tys body) (LMonoTy.mkArrow' τ tys)
  | [], _, _, _, h => by simpa [LExpr.absMulti] using h
  | t :: ts, Δ, body, τ, h => by
    have ih := HasTypeA_absMulti m (tys := ts) (Δ := t :: Δ) (body := body) (τ := τ)
      (by simpa [List.reverse_cons, List.append_assoc] using h)
    simp only [LExpr.absMulti, List.foldr_cons, LMonoTy.mkArrow'_cons] at ih ⊢
    exact .abs ih

/-- The bound variables `getBVars` lists, inside abstractions over `tys`, have the types
    `tys`. -/
private theorem getBVars_hasType (m : T.Metadata) :
    ∀ (tys Δ : List LMonoTy),
      List.Rel₂ (LExpr.HasTypeA (tys.reverse ++ Δ)) (getBVars (T := T) m tys.length) tys
  | [], _ => by simp only [List.length_nil, getBVars, List.range_zero, List.reverse_nil,
      List.map_nil]; exact .nil
  | t :: ts, Δ => by
    have hb : getBVars (T := T) m (t :: ts).length =
        .bvar m ts.length :: getBVars (T := T) m ts.length := by
      simp [getBVars, List.range_succ]
    rw [hb]
    refine .cons (.bvar ?_) ?_
    · simp [List.reverse_cons, List.append_assoc]
    · simpa [List.reverse_cons, List.append_assoc] using getBVars_hasType m ts (t :: Δ)

/-- Closed typed expressions keep their types under any binders. -/
private theorem HasTypeA_rel₂_weaken {Δ : List LMonoTy} {es : List (LExpr T.mono)} {tys : List LMonoTy}
    (h : List.Rel₂ (LExpr.HasTypeA []) es tys) : List.Rel₂ (LExpr.HasTypeA Δ) es tys :=
  h.imp fun _ _ he => HasTypeA_weaken he (HasTypeA_nil_lcAt he)

/-- **A recursive call built for the eliminator's evaluator is well typed.** Given the
    substitution `S` of the evaluated call, a field value `r` typed at its field type under `S`
    and case functions typed at the case types under `S`, the call is typed at the field's
    recursive argument type in the cases (`genRecTy`) under `S`: the inner eliminator is
    annotated with its type under `S`. -/
theorem elimRecCall_hasType [Inhabited T.IDMeta] {block : MutualDatatype T.IDMeta}
    (hna : NoArrowDatatype block) {S : Subst} (m : T.Metadata) {cases : List (LExpr T.mono)}
    (hcases : List.Rel₂ (LExpr.HasTypeA []) cases ((elimCaseTypes block).map (LMonoTy.subst S)))
    {ty : LMonoTy} {d : LDatatype T.IDMeta} (hf : findRecTy block ty = some d)
    {r : LExpr T.mono} (hr : LExpr.HasTypeA [] r (ty.subst S)) :
    ∃ gty, genRecTy block (elimRetTyVars block) ty = some gty ∧
      ∃ e, elimRecCall block r ty cases (some S) m = some e ∧
        LExpr.HasTypeA [] e (gty.subst S) := by
  obtain ⟨hmem, hshape, hgen⟩ := findRecTy_spec hna ty d hf
  obtain ⟨j, hj⟩ := findIdx?_dataDefault_self hmem
  have hjlt := lt_length_elimRetTyVars (List.findIdx?_eq_some_iff_getElem.mp hj).1
  obtain ⟨β, hβ⟩ : ∃ β, (elimRetTyVars block)[j]? = some β :=
    ⟨_, List.getElem?_eq_getElem hjlt⟩
  refine ⟨LMonoTy.mkArrow' (.ftvar β) ty.getArrowArgs, by rw [hgen, hj, Option.bind_some, hβ]; rfl, ?_⟩
  have hinst : elimInstTy block S d =
      some (LMonoTy.mkArrow' (LMonoTy.subst S (.ftvar β))
        ((dataDefault d).subst S :: (elimCaseTypes block).map (LMonoTy.subst S))) := by
    simp only [elimInstTy, hj, Option.map_some, elimFuncTy, hβ, Option.getD_some,
      subst_mkArrow', List.map_cons]
  have hop : LExpr.HasTypeA [] (LExpr.op m (elimFuncName d) (elimInstTy block S d))
      (LMonoTy.mkArrow' (LMonoTy.subst S (.ftvar β))
        ((dataDefault d).subst S :: (elimCaseTypes block).map (LMonoTy.subst S))) := by
    rw [hinst]; exact .op
  have hrty : LMonoTy.subst S ty = LMonoTy.mkArrow' ((dataDefault d).subst S)
      (ty.getArrowArgs.map (LMonoTy.subst S)) := by
    have h := congrArg (LMonoTy.subst S) hshape
    rw [subst_mkArrow'] at h
    exact h
  simp only [elimRecCall, hf, Option.map_some, Option.bind_some, Option.some.injEq,
    exists_eq_left']
  by_cases heq : (ty == dataDefault d) = true
  · have hty : ty = dataDefault d := by simpa using heq
    simp only [recTyStructure, heq, ite_true]
    have hargs : ty.getArrowArgs = [] := by
      rw [hty]; exact getArrowArgs_dataDefault (hna d hmem)
    rw [hargs, LMonoTy.mkArrow'_nil]
    exact HasTypeA_mkApp m hop (.cons (hty ▸ hr) hcases)
  · simp only [recTyStructure, heq, Bool.false_eq_true, ite_false]
    rw [subst_mkArrow']
    apply HasTypeA_absMulti m
    refine HasTypeA_mkApp m (HasTypeA_weaken hop (HasTypeA_nil_lcAt hop))
      (.cons ?_ (HasTypeA_rel₂_weaken hcases))
    refine HasTypeA_mkApp m (HasTypeA_weaken (hrty ▸ hr) (HasTypeA_nil_lcAt hr)) ?_
    have h := getBVars_hasType (T := T) m (ty.getArrowArgs.map (LMonoTy.subst S)) []
    simpa only [List.length_map, List.append_nil] using h

/-- When `R` relates `l1` to `l2.map g` elementwise, `R` after `g` relates `l1` to `l2`. -/
private theorem rel₂_of_map_right {α β γ : Type} {R : α → γ → Prop} {g : β → γ} :
    ∀ {l1 : List α} {l2 : List β}, List.Rel₂ R l1 (l2.map g) →
      List.Rel₂ (fun a b => R a (g b)) l1 l2
  | [], [], _ => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (rel₂_of_map_right hs)
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- The recursive calls the evaluator builds for the fields of a constructor are typed at the
    recursive argument types of the case function. -/
private theorem recCalls_hasType [Inhabited T.IDMeta] {block : MutualDatatype T.IDMeta}
    (hna : NoArrowDatatype block) {S : Subst} (m : T.Metadata) {cases : List (LExpr T.mono)}
    (hcases : List.Rel₂ (LExpr.HasTypeA []) cases ((elimCaseTypes block).map (LMonoTy.subst S))) :
    ∀ {as : List (LExpr T.mono)} {args : List (Identifier T.IDMeta × LMonoTy)},
      List.Rel₂ (fun a f => LExpr.HasTypeA [] a (f.2.subst S)) as args →
      List.Rel₂ (LExpr.HasTypeA [])
        (((as.zip (args.map Prod.snd)).filter (fun p => isRecTy block p.2)).filterMap
          (fun (r, rty) => elimRecCall block r rty cases (some S) m))
        ((args.filterMap fun a => genRecTy block (elimRetTyVars block) a.2).map
          (LMonoTy.subst S))
  | [], [], .nil => by simpa using List.Rel₂.nil
  | a :: as, f :: args, .cons ha hrest => by
    have ih := recCalls_hasType hna m hcases hrest
    simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
    cases hf : findRecTy block f.2 with
    | none =>
      have hrec : isRecTy block f.2 = false := by simp [isRecTy, hf]
      have hgen := genRecTy_eq_none hna (elimRetTyVars block) f.2 hf
      simp only [hrec, Bool.false_eq_true, ite_false, List.filterMap_cons, hgen]
      exact ih
    | some d =>
      have hrec : isRecTy block f.2 = true := by simp [isRecTy, hf]
      obtain ⟨gty, hgen, e, he, hety⟩ := elimRecCall_hasType hna m hcases hf ha
      simp only [hrec, ite_true, List.filterMap_cons, he, hgen, List.map_cons]
      exact .cons hety ih

/-- **The eliminator's evaluator returns a well-typed result.** Called at an instance of the
    eliminator's type (under `σ`) on a constructor application (recognized by `matchConstr`)
    whose arguments are typed at the constructor's field types and on case functions typed at
    the case types, all under `σ`, the evaluator returns the constructor's case function `f`
    applied to the arguments and the recursive calls (`elimConcreteEval_isSome`). That result
    has the eliminator's result type under `σ`, which is what `LFunc.InterpConsistentEval`
    needs to constrain the eliminator at the constructor. -/
theorem elimConcreteEval_hasType [BEq T.Identifier] [Inhabited T.IDMeta]
    {block : MutualDatatype T.IDMeta} (hna : NoArrowDatatype block) (m : T.Metadata)
    {i : Nat} {d : LDatatype T.IDMeta} (hi : block[i]? = some d) (σ : Subst)
    {x : LExpr T.mono} {cases : List (LExpr T.mono)} {ci : Nat} {c : LConstr T.IDMeta}
    {as : List (LExpr T.mono)} {recs : List (LExpr T.mono × LMonoTy)}
    (hmc : matchConstr block x = some (i, ci, c, as, recs))
    (has : List.Rel₂ (fun a f => LExpr.HasTypeA [] a (f.2.subst σ)) as c.args)
    (hcases : List.Rel₂ (LExpr.HasTypeA []) cases ((elimCaseTypes block).map (LMonoTy.subst σ)))
    {f : LExpr T.mono} (hf : cases[blockConstrIdx block i ci]? = some f) :
    LExpr.HasTypeA [] (f.mkApp m (as ++ recs.filterMap (fun (r, rty) =>
        elimRecCall block r rty cases (elimCallSubst block (some ((elimFuncTy block i d).subst σ)) i)
          m)))
      ((LMonoTy.ftvar ((elimRetTyVars block)[i]?.getD "")).subst σ) := by
  obtain ⟨S, hS, hSeq⟩ := elimCallSubst_instance hi σ
  obtain ⟨hout, hcT⟩ := elimFuncTy_subst_eq hSeq
  rw [hS]
  obtain ⟨d', hi', hci, hrecs, _⟩ := matchConstr_spec hmc
  rw [hi] at hi'
  cases hi'
  have hcasesS : List.Rel₂ (LExpr.HasTypeA []) cases
      ((elimCaseTypes block).map (LMonoTy.subst S)) := hcT ▸ hcases
  -- The case function of the constructor and its type.
  have hct : (elimCaseTypes block)[blockConstrIdx block i ci]? =
      some (elimTy block (elimRetTyVars block) i c) := by
    simp [elimCaseTypes, blockConstrs_getElem? hi hci]
  have hfty : LExpr.HasTypeA [] f ((elimTy block (elimRetTyVars block) i c).subst S) := by
    obtain ⟨b, hb, hfb⟩ := hcasesS.getElem?_some hf
    simp only [List.getElem?_map, hct, Option.map_some, Option.some.injEq] at hb
    exact hb ▸ hfb
  -- The field types under `S` and under `σ` agree.
  have hctσ : (elimTy block (elimRetTyVars block) i c).subst S =
      (elimTy block (elimRetTyVars block) i c).subst σ := by
    have h1 := congrArg (·[blockConstrIdx block i ci]?) hcT
    simp only [List.getElem?_map, hct, Option.map_some, Option.some.injEq] at h1
    exact h1
  have hfields : (c.args.map Prod.snd).map (LMonoTy.subst S) =
      (c.args.map Prod.snd).map (LMonoTy.subst σ) := by
    rw [elimTy_eq, subst_mkArrow', subst_mkArrow'] at hctσ
    obtain ⟨_, hins⟩ := LMonoTy.mkArrow'_injective (by simp) hctσ
    rw [List.map_append, List.map_append] at hins
    exact (List.append_inj hins (by simp)).1
  have has' : List.Rel₂ (LExpr.HasTypeA []) as ((c.args.map Prod.snd).map (LMonoTy.subst S)) := by
    rw [hfields, List.map_map]
    exact has.map_right _ (fun _ _ h => h)
  have hasS : List.Rel₂ (fun a f => LExpr.HasTypeA [] a (f.2.subst S)) as c.args := by
    rw [List.map_map] at has'
    exact rel₂_of_map_right has'
  have hrs := recCalls_hasType hna m hcasesS hasS
  rw [← hrecs] at hrs
  have hfty' := hfty
  rw [elimTy_eq, subst_mkArrow', List.map_append] at hfty'
  rw [← hout]
  exact HasTypeA_mkApp m hfty' (has'.append hrs)

end Typing

/-! ## The generated eliminators -/

section ElimFuncs

variable {T : LExprParams}

/-- **The `i`th generated eliminator** is the eliminator of the `i`th datatype of the block,
    evaluated by `elimConcreteEval`, from the datatype and the case functions to the result
    type variable of the datatype. -/
theorem getElem?_elimFuncs [Inhabited T.IDMeta] [BEq T.Identifier]
    {block : MutualDatatype T.IDMeta} {m : T.Metadata} {i : Nat} {fe : LFunc T}
    (h : (elimFuncs block m)[i]? = some fe) :
    ∃ d, block[i]? = some d ∧ fe.name = elimFuncName d ∧
      fe.concreteEval = some (elimConcreteEval block i m) ∧
      fe.output = .ftvar ((elimRetTyVars block)[i]?.getD "") ∧
      fe.inputs.map Prod.snd = dataDefault d :: elimCaseTypes block := by
  simp only [elimFuncs, List.getElem?_mapIdx, Option.map_eq_some_iff] at h
  obtain ⟨d, hd, rfl⟩ := h
  refine ⟨d, hd, rfl, rfl, rfl, ?_⟩
  rw [List.map_snd_zip]
  simp [genArgNames, elimCaseTypes]

/-- The `i`th generated eliminator's type under a substitution is `elimFuncTy` under it. -/
private theorem elimFuncs_instTy [Inhabited T.IDMeta] [BEq T.Identifier]
    {block : MutualDatatype T.IDMeta} {m : T.Metadata} {i : Nat} {fe : LFunc T} {d : LDatatype T.IDMeta}
    (h : (elimFuncs block m)[i]? = some fe) (hi : block[i]? = some d) (σ : Subst) :
    fe.instTy σ = (elimFuncTy block i d).subst σ := by
  obtain ⟨d', hd', _, _, hout, hins⟩ := getElem?_elimFuncs h
  rw [hi] at hd'; cases hd'
  simp only [LFunc.instTy, hout, hins, elimFuncTy, subst_mkArrow', List.map_cons]

end ElimFuncs

/-! ## The tester's instance of the eliminator -/

section TesterTypes

variable {IDMeta : Type}

/-- The result type variables of the eliminators of `block` occur in none of the block's type
    parameters and field types. -/
@[expose] def ElimRetTyVarsFresh (block : MutualDatatype IDMeta) : Prop :=
  ∀ x ∈ elimRetTyVars block, ∀ d ∈ block, x ∉ d.typeArgs ∧
    ∀ c ∈ d.constrs, ∀ a ∈ c.args, x ∉ a.2.freeVars

/-- The result type variables are fresh when every datatype of the block declares only type
    parameters of the first one and every field type uses only its datatype's parameters. -/
theorem elimRetTyVarsFresh_of {block : MutualDatatype IDMeta}
    (hagree : ∀ d ∈ block, ∀ x ∈ d.typeArgs, x ∈ (block.head?.map (·.typeArgs)).getD [])
    (hscoped : ∀ d ∈ block, ∀ c ∈ d.constrs, ∀ a ∈ c.args, ∀ x ∈ a.2.freeVars,
      x ∈ d.typeArgs) :
    ElimRetTyVarsFresh block := by
  intro x hx d hd
  have hnot := freshTypeArgs_not_mem _ _ x hx
  exact ⟨fun h => hnot (hagree d hd x h),
    fun c hc a ha h => hnot (hagree d hd x (hscoped d hd c hc a ha x h))⟩

/-- Each element `x` of `l` is paired with `v` in `l` zipped with a list of `v`s as long as
    `l`. -/
private theorem mem_zip_map_const {α β : Type} {v : β} :
    ∀ {l : List α} {x : α}, x ∈ l → (x, v) ∈ l.zip (l.map fun _ => v)
  | _ :: _, _, .head _ => List.mem_cons_self
  | _ :: _, _, .tail _ h => List.mem_cons_of_mem _ (mem_zip_map_const h)

/-- `elimBoolSubst` sends the result type variable of each datatype of the block to `bool`. -/
theorem elimBoolSubst_retTyVar {block : MutualDatatype IDMeta} {i : Nat} (h : i < block.length) :
    (LMonoTy.ftvar ((elimRetTyVars block)[i]?.getD "")).subst (elimBoolSubst block) = .bool := by
  have hlt := lt_length_elimRetTyVars h
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  exact LMonoTy.subst_ftvar_of_some (Subst.find?_ofZip_of_mem_zip (freshTypeArgs_nodup _ _)
    (mem_zip_map_const (List.getElem_mem hlt)))

/-- `elimBoolSubst` leaves a type without result type variables unchanged. -/
private theorem elimBoolSubst_self {block : MutualDatatype IDMeta} {ty : LMonoTy}
    (h : ∀ x ∈ ty.freeVars, x ∉ elimRetTyVars block) : ty.subst (elimBoolSubst block) = ty :=
  LMonoTy.subst_ofZip_eq_self ty h

/-- **The testers' annotation of an eliminator** is its type under `elimBoolSubst`: whichever
    position of the block `elimInstTy` finds the datatype at, its result type variable goes to
    `bool`. -/
theorem elimInstTy_elimBoolSubst {block : MutualDatatype IDMeta} {i : Nat} {d : LDatatype IDMeta}
    (hi : block[i]? = some d) :
    elimInstTy block (elimBoolSubst block) d =
      some ((elimFuncTy block i d).subst (elimBoolSubst block)) := by
  obtain ⟨j, hj⟩ := findIdx?_dataDefault_self (List.mem_of_getElem? hi)
  simp only [elimInstTy, hj, Option.map_some, elimFuncTy, subst_mkArrow',
    elimBoolSubst_retTyVar (List.findIdx?_eq_some_iff_getElem.mp hj).1,
    elimBoolSubst_retTyVar (List.getElem?_eq_some_iff.mp hi).1]

end TesterTypes

/-! ## The eliminator's interpretation at a constructor -/

section Interp

variable {T : LExprParams}

/-- A property closed under application and abstraction and holding of operators and bound
    variables holds of the result of the eliminator's evaluator at a constructor: the case `f`
    applied to the constructor's arguments `ys` and to the recursive calls (`elimRecCall`), when
    it holds of `ys` and of the case functions `cases`. -/
private theorem elimResult_closed [Inhabited T.IDMeta] (P : LExpr T.mono → Prop)
    (happ : ∀ m a b, P a → P b → P (.app m a b)) (habs : ∀ m n t b, P b → P (.abs m n t b))
    (hop : ∀ m n t, P (.op m n t)) (hbv : ∀ m i, P (.bvar m i))
    {block : MutualDatatype T.IDMeta} {ys cases : List (LExpr T.mono)} {L : List LMonoTy}
    {S : Option Subst} {m : T.Metadata} {f : LExpr T.mono} {g : Nat}
    (hys : ∀ y ∈ ys, P y) (hcases : ∀ a ∈ cases, P a) (hf : cases[g]? = some f) :
    P (f.mkApp m (ys ++ ((ys.zip L).filter (fun p => isRecTy block p.2)).filterMap
      (fun (r, rty) => elimRecCall block r rty cases S m))) := by
  refine LExpr.mkApp_closed P happ m (hcases f (List.mem_of_getElem? hf)) fun a ha => ?_
  rcases List.mem_append.1 ha with ha | ha
  · exact hys a ha
  obtain ⟨⟨r, rty⟩, hmem, hrec⟩ := List.mem_filterMap.1 ha
  have hr := hys r (List.of_mem_zip (List.mem_filter.1 hmem).1).1
  obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.1 hrec
  have hbv' : ∀ n, ∀ b ∈ getBVars (T := T) m n, P b := fun n b hb => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb
    exact hbv _ _
  split
  · exact LExpr.mkApp_closed P happ m (hop _ _ _) (List.forall_mem_cons.2 ⟨hr, hcases⟩)
  · exact LExpr.absMulti_closed P habs m _ (LExpr.mkApp_closed P happ m (hop _ _ _)
      (List.forall_mem_cons.2 ⟨LExpr.mkApp_closed P happ m hr (hbv' _), hcases⟩))

/-- Free-variable substitution (`LExpr.substFvars`) distributes over the result of the
    eliminator's evaluator at a constructor. -/
private theorem substFvars_elimResult [DecidableEq T.IDMeta] [Inhabited T.IDMeta]
    (B : Map T.Identifier (LExpr T.mono)) {block : MutualDatatype T.IDMeta}
    {ys cases : List (LExpr T.mono)} {L : List LMonoTy} {S : Option Subst} {m : T.Metadata}
    {f : LExpr T.mono} :
    (f.mkApp m (ys ++ ((ys.zip L).filter (fun p => isRecTy block p.2)).filterMap
      (fun (r, rty) => elimRecCall block r rty cases S m))).substFvars B =
    (f.substFvars B).mkApp m (ys.map (·.substFvars B) ++
      (((ys.map (·.substFvars B)).zip L).filter (fun p => isRecTy block p.2)).filterMap
        (fun (r, rty) => elimRecCall block r rty (cases.map (·.substFvars B)) S m)) := by
  have habs : ∀ (tys : List LMonoTy) (b : LExpr T.mono),
      (LExpr.absMulti m tys b).substFvars B = LExpr.absMulti m tys (b.substFvars B) := by
    intro tys b
    induction tys with
    | nil => rfl
    | cons t tys ih => exact (LExpr.substFvars_abs _ _ _ _ B).trans (congrArg _ ih)
  rw [LExpr.substFvars_mkApp, List.map_append, List.map_filterMap, List.zip_map_left,
    List.filter_map, List.filterMap_map]
  simp only [Function.comp_def, Prod.map, id]
  congr 2; congr 1
  funext ⟨r, rty⟩
  simp only [elimRecCall, Option.map_map]
  congr 1; funext d
  cases h : recTyStructure d rty <;>
    simp [h, LExpr.substFvars_mkApp, habs, getBVars, Function.comp_def]

/-- The name of the `i`-th free variable standing for an argument. -/
@[expose] def argName {IDMeta : Type} [Inhabited IDMeta] (i : Nat) : Identifier IDMeta :=
  ⟨String.ofList (List.replicate (i + 1) 'x'), default⟩

/-- `argName` is injective. -/
theorem argName_inj {IDMeta : Type} [Inhabited IDMeta] {i j : Nat}
    (h : (argName i : Identifier IDMeta) = argName j) : i = j := by
  simp only [argName, Identifier.mk.injEq, and_true] at h
  have := congrArg List.length (String.ofList_injective h)
  simpa using this

/-- The bindings of the names `argName k, argName (k + 1), …` to `as`. -/
private def argBinds [Inhabited T.IDMeta] {α : Type} : Nat → List α →
    List (Identifier T.IDMeta × α)
  | _, [] => []
  | k, a :: as => (argName k, a) :: argBinds (k + 1) as

/-- The values `argBinds` binds are the given values. -/
private theorem argBinds_map_snd [Inhabited T.IDMeta] {α : Type} :
    ∀ (k : Nat) (as : List α), (argBinds (T := T) k as).map Prod.snd = as
  | _, [] => rfl
  | k, _ :: as => congrArg _ (argBinds_map_snd (k + 1) as)

/-- The names `argBinds` binds depend only on the number of values. -/
private theorem argBinds_map_fst [Inhabited T.IDMeta] {α β : Type} :
    ∀ (k : Nat) (as : List α) (bs : List β), as.length = bs.length →
      (argBinds (T := T) k as).map Prod.fst = (argBinds (T := T) k bs).map Prod.fst
  | _, [], [], _ => rfl
  | k, _ :: as, _ :: bs, h => congrArg _ (argBinds_map_fst (k + 1) as bs (by simpa using h))
  | _, [], _ :: _, h | _, _ :: _, [], h => by simp at h

/-- Pairing the names of `argBinds k as` with `bs` of the same length binds them to `bs`. -/
private theorem argBinds_zip [Inhabited T.IDMeta] {α β : Type} :
    ∀ (k : Nat) (as : List α) (bs : List β), as.length = bs.length →
      ((argBinds (T := T) k as).map Prod.fst).zip bs = argBinds (T := T) k bs
  | _, [], [], _ => rfl
  | k, _ :: as, _ :: bs, h => congrArg _ (argBinds_zip (k + 1) as bs (by simpa using h))
  | _, [], _ :: _, h | _, _ :: _, [], h => by simp at h

/-- `argBinds k as` binds `argName (k + j)` to the `j`th value. -/
private theorem find?_argBinds [DecidableEq T.IDMeta] [Inhabited T.IDMeta] {α : Type} :
    ∀ (k : Nat) (as : List α) (j : Nat),
      Map.find? (argBinds (T := T) k as) (argName (k + j)) = as[j]?
  | _, [], _ => rfl
  | k, a :: as, 0 => by simp [argBinds, Map.find?]
  | k, a :: as, j + 1 => by
    have hne : (argName k : Identifier T.IDMeta) ≠ argName (k + (j + 1)) := fun h => by
      have := argName_inj h; omega
    simp only [argBinds, Map.find?, hne, ↓reduceIte, List.getElem?_cons_succ]
    rw [show k + (j + 1) = k + 1 + j by omega]
    exact find?_argBinds (k + 1) as j

/-- Free variables `argName k, argName (k + 1), …` standing for the expressions `zs`, each with
    the metadata of its expression and annotated with its type in `tys`. -/
private def freeFor [Inhabited T.IDMeta] : Nat → List (LExpr T.mono) → List LMonoTy →
    List (LExpr T.mono)
  | k, z :: zs, t :: ts => .fvar z.metadata (argName k) (some t) :: freeFor (k + 1) zs ts
  | _, _, _ => []

/-- The free variables standing for expressions typed by `g` have the same types. -/
private theorem freeFor_ty [Inhabited T.IDMeta] {α : Type} {g : α → LMonoTy} :
    ∀ (k : Nat) {zs : List (LExpr T.mono)} {as : List α},
      List.Rel₂ (fun z a => LExpr.HasTypeA [] z (g a)) zs as →
      List.Rel₂ (fun v a => LExpr.HasTypeA [] v (g a)) (freeFor k zs (as.map g)) as
  | _, _, _, .nil => .nil
  | k, _, _, .cons _ h => .cons .fvar (freeFor_ty (k + 1) h)

/-- The free variables hold no constant, so they are `ctorsIn` in every factory. -/
private theorem freeFor_ctorsIn [Inhabited T.IDMeta] {F : Factory T} :
    ∀ (k : Nat) (zs : List (LExpr T.mono)) (ts : List LMonoTy),
      ∀ v ∈ freeFor k zs ts, v.CtorsIn F
  | k, _ :: zs, _ :: ts, v, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact LExpr.ctorsIn_fvar
    · exact freeFor_ctorsIn (k + 1) zs ts v h
  | _, [], _, _, h | _, _ :: _, [], _, h => by simp [freeFor] at h

/-- The free variables are annotated as `tyMap` binds their names. -/
private theorem freeFor_annotated [DecidableEq T.IDMeta] [Inhabited T.IDMeta]
    {tyMap : Map T.Identifier LMonoTy} : ∀ (k : Nat) (zs : List (LExpr T.mono))
      (ts : List LMonoTy), (∀ j t, ts[j]? = some t → tyMap.find? (argName (k + j)) = some t) →
      ∀ v ∈ freeFor k zs ts, fvars_annotated_by tyMap v
  | k, _ :: zs, t :: ts, h, v, hv => by
    rcases List.mem_cons.1 hv with rfl | hv
    · intro t' ht'
      have h0 := h 0 t rfl
      rw [Nat.add_zero] at h0
      rw [h0] at ht'
      exact Option.some.inj ht'
    · refine freeFor_annotated (k + 1) zs ts (fun j t' ht' => ?_) v hv
      rw [show k + 1 + j = k + (j + 1) by omega]
      exact h (j + 1) t' ht'
  | _, [], _, _, _, h | _, _ :: _, [], _, _, h => by simp [freeFor] at h

/-- Substituting the expressions for their free variables gives back the expressions. -/
private theorem freeFor_substFvars [DecidableEq T.IDMeta] [Inhabited T.IDMeta]
    {B : Map T.Identifier (LExpr T.mono)} : ∀ (k : Nat) {zs : List (LExpr T.mono)}
      {ts : List LMonoTy}, zs.length = ts.length →
      (∀ j < zs.length, B.find? (argName (k + j)) = zs[j]?) →
      (freeFor k zs ts).map (·.substFvars B) = zs
  | _, [], [], _, _ => rfl
  | k, z :: zs, _ :: ts, hl, h => by
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero, List.getElem?_cons_zero] at h0
    simp only [freeFor, List.map_cons]
    rw [LExpr.substFvars_unfold]
    simp only [h0]
    congr 1
    · cases z <;> rfl
    · refine freeFor_substFvars (k + 1) (by simpa using hl) fun j hj => ?_
      rw [show k + 1 + j = k + (j + 1) by omega]
      exact h (j + 1) (Nat.succ_lt_succ hj)
  | _, [], _ :: _, hl, _ | _, _ :: _, [], hl, _ => by simp at hl

/-- Substituting free variables (`LExpr.substFvars`) in arguments keeps their denotations when the
    substituted variables take the values of their replacements (`substFvars_denote`). -/
private theorem denoteArgs_substFvars [DecidableEq T.IDMeta] {tc : TyConstrInterp}
    {op : OpInterp tc} {fvarVal : FreeVarVal T tc} {vt : TyVarVal}
    {B : List (T.Identifier × LExpr T.mono)} {sB : List (Identifier T.IDMeta × LSort)}
    {tys : List LMonoTy} (hA : HList (SortDenote tc) (sB.map Prod.snd))
    (h_keys : B.map Prod.fst = sB.map Prod.fst) (h_len : B.length = sB.length)
    (h_tys_len : tys.length = B.length)
    (h_sorts : sB.map Prod.snd = tys.map (LMonoTy.substTyVars vt))
    (h_wt : List.Rel₂ (LExpr.HasTypeA []) (B.map Prod.snd) tys)
    (h_denotes : hA = HList.cast h_sorts.symm
      (denoteArgs tc op fvarVal vt .nil (B.map Prod.snd) tys h_wt))
    (h_lc : ∀ (k : T.Identifier) (v : LExpr T.mono), Map.find? B k = some v → v.lcAt 0 = true) :
    ∀ {es : List (LExpr T.mono)} {ts : List LMonoTy} (h : List.Rel₂ (LExpr.HasTypeA []) es ts)
      (h' : List.Rel₂ (LExpr.HasTypeA []) (es.map (·.substFvars B)) ts),
      (∀ e ∈ es, fvars_annotated_by ((B.map Prod.fst).zip tys) e) →
      denoteArgs tc op fvarVal vt .nil (es.map (·.substFvars B)) ts h' =
        denoteArgs tc op (fvarVal.withArgs sB hA) vt .nil es ts h
  | _, _, .nil, _, _ => rfl
  | e :: es, _ :: _, .cons he hes, h', hann => by
    show HList.cons _ _ = HList.cons _ _
    congr 1
    · exact substFvars_denote tc op fvarVal vt .nil he h'.head hA h_keys h_len h_tys_len h_sorts
        h_wt h_denotes (hann e List.mem_cons_self) h_lc
    · exact denoteArgs_substFvars hA h_keys h_len h_tys_len h_sorts h_wt h_denotes h_lc hes
        h'.tail fun e he => hann e (List.mem_cons_of_mem _ he)

/-- The eliminator's evaluator at a constructor `c` applied to arguments `ys` typed at its field
    types, with case functions `cases` typed at the case types: the evaluator returns the case
    `f` of `c` applied to `ys` and to the recursive calls, and the call and the result are well
    typed. -/
private theorem elimConcreteEval_ctor_typed [DecidableEq T.IDMeta] [Inhabited T.IDMeta]
    {block : MutualDatatype T.IDMeta} (hna : NoArrowDatatype block) (hu : ConstrNamesUnique block)
    {m : T.Metadata} {i : Nat} {fe : LFunc T} (hfe : (elimFuncs block m)[i]? = some fe)
    {d : LDatatype T.IDMeta} (hi : block[i]? = some d) {ci : Nat} {c : LConstr T.IDMeta}
    (hci : d.constrs[ci]? = some c) (σ : Subst) (mo mc md : T.Metadata)
    {ys : List (LExpr T.mono)}
    (hys : List.Rel₂ (fun y a => LExpr.HasTypeA [] y (a.2.subst σ)) ys c.args)
    {cases : List (LExpr T.mono)}
    (hcases : List.Rel₂ (LExpr.HasTypeA []) cases ((elimCaseTypes block).map (LMonoTy.subst σ)))
    {f : LExpr T.mono} (hf : cases[blockConstrIdx block i ci]? = some f) :
    let x := (LExpr.op mo c.name
      (some ((LMonoTy.mkArrow' (dataDefault d) (c.args.map Prod.snd)).subst σ))).mkApp mc ys
    let r := f.mkApp m (ys ++ ((ys.zip (c.args.map Prod.snd)).filter
      (fun p => isRecTy block p.2)).filterMap (fun (r, rty) =>
        elimRecCall block r rty cases (elimCallSubst block (some (fe.instTy σ)) i) m))
    elimConcreteEval block i m md (some (fe.instTy σ)) (x :: cases) = some r ∧
      List.Rel₂ (LExpr.HasTypeA []) (x :: cases) ((fe.inputs.map Prod.snd).map (LMonoTy.subst σ)) ∧
      LExpr.HasTypeA [] r (LMonoTy.subst σ fe.output) := by
  intro x r
  obtain ⟨d', hd', _, _, hout, hins⟩ := getElem?_elimFuncs hfe
  rw [hi] at hd'; cases hd'
  have hinst := elimFuncs_instTy hfe hi σ
  have hmc := matchConstr_ctorApp hu hi hci mo mc
    (some ((LMonoTy.mkArrow' (dataDefault d) (c.args.map Prod.snd)).subst σ)) ys
  have hlen : cases.length = blockConstrCount block := by
    rw [hcases.length_eq, List.length_map, elimCaseTypes_length]
  have hys' : List.Rel₂ (LExpr.HasTypeA []) ys ((c.args.map Prod.snd).map (LMonoTy.subst σ)) := by
    rw [List.map_map]; exact hys.map_right _ (fun _ _ h => h)
  have hx : LExpr.HasTypeA [] x ((dataDefault d).subst σ) := by
    refine HasTypeA_mkApp mc ?_ hys'
    rw [← subst_mkArrow']; exact .op
  have h_res := elimConcreteEval_hasType hna m hi σ hmc hys hcases hf
  rw [← hinst, ← hout] at h_res
  refine ⟨elimConcreteEval_isSome m md (some (fe.instTy σ)) hmc hlen hf, ?_, h_res⟩
  simp only [hins, List.map_cons]
  exact .cons hx hcases

/-- **At a constructor, a model consistent with the eliminator's evaluator interprets the
    eliminator as the case of the constructor.** Take the `i`th generated eliminator `fe` of a
    block, an instance `σ` of its type, the constructor `c` (at position `ci` of the `i`th
    datatype) applied to arguments `ys` typed at its field types under `σ` and annotated at its
    type under `σ`, and case functions `cases` typed at the case types under `σ`. The evaluator
    returns `c`'s case `f` applied to `ys` and to the recursive calls `rs`; the call and the
    result are well typed; so `LFunc.InterpConsistentEval` equates the interpretation of `fe` on
    the denotations of the arguments with the denotation of the result. This holds for every
    constructor, including those with fields of a datatype of the block, and for all arguments
    `ys` and `cases`, whatever datatype values they hold. -/
theorem elimConcreteEval_ctor_interp [DecidableEq T.IDMeta] [Inhabited T.IDMeta]
    {tc : TyConstrInterp} {op : OpInterp tc} {block : MutualDatatype T.IDMeta}
    (hna : NoArrowDatatype block) (hu : ConstrNamesUnique block) {m : T.Metadata} {i : Nat}
    {fe : LFunc T} (hfe : (elimFuncs block m)[i]? = some fe) {F : Factory T}
    (hIC : LFunc.InterpConsistentEval tc op F fe (elimConcreteEval block i m))
    {d : LDatatype T.IDMeta} (hi : block[i]? = some d) {ci : Nat} {c : LConstr T.IDMeta}
    (hci : d.constrs[ci]? = some c) (σ : Subst) (mo mc md : T.Metadata)
    {ys : List (LExpr T.mono)}
    (hys : List.Rel₂ (fun y a => LExpr.HasTypeA [] y (a.2.subst σ)) ys c.args)
    {cases : List (LExpr T.mono)}
    (hcases : List.Rel₂ (LExpr.HasTypeA []) cases ((elimCaseTypes block).map (LMonoTy.subst σ)))
    {f : LExpr T.mono} (hf : cases[blockConstrIdx block i ci]? = some f) :
    let x := (LExpr.op mo c.name
      (some ((LMonoTy.mkArrow' (dataDefault d) (c.args.map Prod.snd)).subst σ))).mkApp mc ys
    let inTys := (fe.inputs.map Prod.snd).map (LMonoTy.subst σ)
    let outTy := LMonoTy.subst σ fe.output
    ∃ rs, elimConcreteEval block i m md (some (fe.instTy σ)) (x :: cases) =
        some (f.mkApp m (ys ++ rs)) ∧
      ∃ (h_args : List.Rel₂ (LExpr.HasTypeA []) (x :: cases) inTys)
        (h_res : LExpr.HasTypeA [] (f.mkApp m (ys ++ rs)) outTy),
        ∀ (vt : TyVarVal) (fvarVal : FreeVarVal T tc),
          LExpr.denote tc op fvarVal vt .nil (f.mkApp m (ys ++ rs)) outTy h_res =
            SortDenote.applyArgs tc
              (op fe.name.name (LSort.mkArrow (outTy.substTyVars vt)
                (inTys.map (LMonoTy.substTyVars vt))))
              (denoteArgs tc op fvarVal vt .nil (x :: cases) inTys h_args) := by
  intro x inTys outTy
  obtain ⟨heval, h_args, h_res⟩ :=
    elimConcreteEval_ctor_typed hna hu hfe hi hci σ mo mc md hys hcases hf
  refine ⟨_, heval, h_args, h_res, fun vt fvarVal => ?_⟩
  -- Fresh free variables `ys'` and `cases'` stand for `ys` and `cases`; the bindings `B` map
  -- them back.
  let yTys := c.args.map fun a : T.Identifier × LMonoTy => LMonoTy.subst σ a.2
  let cTys := (elimCaseTypes block).map (LMonoTy.subst σ)
  let n := ys.length
  let ys' := freeFor 0 ys yTys
  let cases' := freeFor n cases cTys
  let B : Map T.Identifier (LExpr T.mono) := argBinds (T := T) 0 (ys ++ cases)
  let tysB := yTys ++ cTys
  have hyl : ys.length = yTys.length := by simpa [yTys] using hys.length_eq
  have hcl : cases.length = cTys.length := hcases.length_eq
  have hBl : (ys ++ cases).length = tysB.length := by simp [tysB, hyl, hcl]
  have hysT : List.Rel₂ (fun y a => LExpr.HasTypeA [] y (a.2.subst σ)) ys' c.args :=
    freeFor_ty (g := fun a : T.Identifier × LMonoTy => LMonoTy.subst σ a.2) 0 hys
  have hcasesT : List.Rel₂ (LExpr.HasTypeA []) cases' cTys := by
    have h := freeFor_ty (g := id) n (as := cTys) hcases
    rw [List.map_id] at h
    exact h
  have hysS : ys'.map (·.substFvars B) = ys := freeFor_substFvars 0 hyl fun j hj => by
    rw [find?_argBinds, List.getElem?_append_left hj]
  have hcS : cases'.map (·.substFvars B) = cases := freeFor_substFvars n hcl fun j hj => by
    have h := find?_argBinds (T := T) 0 (ys ++ cases) (n + j)
    rw [Nat.zero_add] at h
    rw [h, List.getElem?_append_right (by omega)]
    simp [n]
  obtain ⟨f', hf', hfS⟩ := Option.map_eq_some_iff.1
    (by rw [← List.getElem?_map, hcS]; exact hf :
      cases'[blockConstrIdx block i ci]?.map (·.substFvars B) = some f)
  let x' := (LExpr.op mo c.name
      (some ((LMonoTy.mkArrow' (dataDefault d) (c.args.map Prod.snd)).subst σ))).mkApp mc ys'
  obtain ⟨heval', h_args', h_res'⟩ :=
    elimConcreteEval_ctor_typed hna hu hfe hi hci σ mo mc md hysT hcasesT hf'
  -- The fresh variables take the denotations of `ys` and `cases`.
  let sB := argBinds (T := T) 0 (tysB.map (LMonoTy.substTyVars vt))
  have h_keys : B.map Prod.fst = sB.map Prod.fst := argBinds_map_fst 0 _ _ (by simpa using hBl)
  have h_len : B.length = sB.length := by
    rw [← List.length_map (f := Prod.fst), h_keys, List.length_map]
  have h_tys_len : tysB.length = B.length := by
    have h := congrArg List.length (argBinds_map_snd (T := T) 0 (ys ++ cases))
    rw [List.length_map] at h
    show tysB.length = (argBinds 0 (ys ++ cases)).length
    rw [h]; exact hBl.symm
  have h_sorts : sB.map Prod.snd = tysB.map (LMonoTy.substTyVars vt) := argBinds_map_snd 0 _
  have h_wt : List.Rel₂ (LExpr.HasTypeA []) (B.map Prod.snd) tysB := by
    rw [argBinds_map_snd]
    exact (List.Rel₂.map_right (S := LExpr.HasTypeA [])
      (fun a : T.Identifier × LMonoTy => LMonoTy.subst σ a.2) (fun _ _ h => h) hys).append hcases
  have h_lc : ∀ k v, Map.find? B k = some v → v.lcAt 0 = true := fun k v hv => by
    obtain ⟨_, -, ht⟩ := h_wt.exists_of_mem_left
      (List.mem_map_of_mem (f := Prod.snd) (Map.find?_mem B k v hv))
    exact HasTypeA_nil_lcAt ht
  let hA := HList.cast h_sorts.symm (denoteArgs tc op fvarVal vt .nil (B.map Prod.snd) tysB h_wt)
  -- The fresh variables are annotated with the types `tysB` the bindings give them.
  have hT : ∀ j, Map.find? ((B.map Prod.fst).zip tysB) (argName (0 + j)) = tysB[j]? := by
    rw [argBinds_zip 0 _ _ hBl]; exact find?_argBinds 0 tysB
  have hysA := freeFor_annotated (tyMap := (B.map Prod.fst).zip tysB) 0 ys yTys fun j t ht => by
    rw [hT, List.getElem?_append_left (List.getElem?_eq_some_iff.1 ht).1]; exact ht
  have hcasesA := freeFor_annotated (tyMap := (B.map Prod.fst).zip tysB) n cases cTys
      fun j t ht => by
    have h := hT (n + j)
    rw [Nat.zero_add] at h
    rw [h, List.getElem?_append_right (by simp [n, hyl])]
    simpa [n, hyl] using ht
  let PA := fvars_annotated_by ((B.map Prod.fst).zip tysB)
  have hrA := elimResult_closed (block := block) (L := c.args.map Prod.snd)
    (S := elimCallSubst block (some (fe.instTy σ)) i) (m := m) PA (fun _ _ _ ha hb => ⟨ha, hb⟩)
    (fun _ _ _ _ h => h)
    (fun _ _ _ => trivial) (fun _ _ => trivial) hysA hcasesA hf'
  have hxA : PA x' :=
    LExpr.mkApp_closed PA (fun _ _ _ ha hb => ⟨ha, hb⟩) mc trivial hysA
  -- On the fresh variables, the call and its result are `ctorsIn`.
  have hrG := elimResult_closed (block := block) (L := c.args.map Prod.snd)
    (S := elimCallSubst block (some (fe.instTy σ)) i) (m := m) (LExpr.CtorsIn F)
    (fun _ _ _ ha hb => LExpr.ctorsIn_app.2 ⟨ha, hb⟩)
    (fun _ _ _ _ h => LExpr.ctorsIn_abs.2 h) (fun _ _ _ => LExpr.ctorsIn_op)
    (fun _ _ => LExpr.ctorsIn_bvar) (freeFor_ctorsIn 0 ys yTys)
    (freeFor_ctorsIn n cases cTys) hf'
  have hxG : x'.CtorsIn F :=
    LExpr.ctorsIn_mkApp mc LExpr.ctorsIn_op (freeFor_ctorsIn 0 ys yTys)
  unfold LFunc.InterpConsistentEval at hIC
  have hden := hIC vt (fvarVal.withArgs sB hA) md σ (x' :: cases') _ heval'
    (List.forall_mem_cons.2 ⟨hxG, freeFor_ctorsIn n cases cTys⟩) hrG h_args' h_res'
  -- Substituting `ys` and `cases` back gives the call and the result.
  have hrS := substFvars_elimResult B (ys := ys') (cases := cases') (f := f')
    (L := c.args.map Prod.snd) (S := elimCallSubst block (some (fe.instTy σ)) i) (m := m)
    (block := block)
  rw [hfS, hysS, hcS] at hrS
  have hxS : x'.substFvars B = x := by
    rw [LExpr.substFvars_mkApp, LExpr.substFvars_op', hysS]
  have hargs : ∀ es (hes : (x' :: cases').map (·.substFvars B) = es)
      (h : List.Rel₂ (LExpr.HasTypeA []) es inTys),
      denoteArgs tc op fvarVal vt .nil es inTys h =
        denoteArgs tc op (fvarVal.withArgs sB hA) vt .nil (x' :: cases') inTys h_args' := by
    rintro _ rfl h
    exact denoteArgs_substFvars hA h_keys h_len h_tys_len h_sorts h_wt rfl h_lc h_args' h
      (List.forall_mem_cons.2 ⟨hxA, hcasesA⟩)
  rw [hargs _ (by rw [List.map_cons, hxS, hcS]) h_args, ← hden]
  rw [denote_congr_expr tc op fvarVal vt hrS.symm h_res (by rw [hrS]; exact h_res)]
  exact substFvars_denote tc op fvarVal vt .nil h_res' _ hA h_keys h_len h_tys_len h_sorts h_wt
    rfl hrA h_lc

/-- A typed application of a function to arguments types the function at an arrow from types
    of the arguments. -/
private theorem HasTypeA_mkApp_inv {Δ : List LMonoTy} (m : T.Metadata) :
    ∀ {f : LExpr T.mono} {args : List (LExpr T.mono)} {τ : LMonoTy},
      LExpr.HasTypeA Δ (f.mkApp m args) τ →
      ∃ tys, LExpr.HasTypeA Δ f (LMonoTy.mkArrow' τ tys) ∧ List.Rel₂ (LExpr.HasTypeA Δ) args tys
  | _, [], _, h => ⟨[], by simpa [LExpr.mkApp] using h, .nil⟩
  | f, a :: as, τ, h => by
    simp only [LExpr.mkApp] at h
    obtain ⟨tys, happ, has⟩ := HasTypeA_mkApp_inv m h
    cases happ with
    | app hfn harg => exact ⟨_ :: tys, hfn, .cons harg has⟩

/-- An abstraction over `ts` whose body is a Boolean constant, applied to arguments of types
    `ts`, denotes the constant. Stated for any function `g` that denotes like the abstraction. -/
private theorem denote_mkApp_const {tc : TyConstrInterp} {op : OpInterp tc}
    {fvarVal : FreeVarVal T tc} {vt : TyVarVal} {b : Bool} {mb m' m2 : T.Metadata} :
    ∀ (ts : List LMonoTy) {Δ Δ' : List LMonoTy} (bv : BVarVal tc vt Δ) (bv' : BVarVal tc vt Δ')
      (g : LExpr T.mono) (as : List (LExpr T.mono))
      (hg : LExpr.HasTypeA Δ g (LMonoTy.mkArrow' .bool ts))
      (hA : LExpr.HasTypeA Δ' (LExpr.absMulti m' ts (.const mb (.boolConst b)))
        (LMonoTy.mkArrow' .bool ts)),
      LExpr.denote tc op fvarVal vt bv g _ hg =
        LExpr.denote tc op fvarVal vt bv' (LExpr.absMulti m' ts (.const mb (.boolConst b))) _ hA →
      List.Rel₂ (LExpr.HasTypeA Δ) as ts →
      ∀ (h : LExpr.HasTypeA Δ (g.mkApp m2 as) .bool),
        (LExpr.denote tc op fvarVal vt bv (g.mkApp m2 as) .bool h : Bool) = b
  | [], _, _, bv, bv', g, [], hg, hA, heq, .nil, h => by
    have e : (LExpr.denote tc op fvarVal vt bv (g.mkApp m2 []) .bool h : Bool) =
        LExpr.denote tc op fvarVal vt bv g _ hg := rfl
    exact (e.trans heq).trans (denote_boolConst tc op fvarVal vt bv' hA)
  | t :: ts, Δ, Δ', bv, bv', g, a :: as, hg, hA, heq, .cons ha has, h => by
    have hg' : LExpr.HasTypeA Δ g (.arrow t (LMonoTy.mkArrow' .bool ts)) := hg
    have happ : LExpr.HasTypeA Δ (.app m2 g a) (LMonoTy.mkArrow' .bool ts) := .app hg' ha
    have hbody : LExpr.HasTypeA (t :: Δ') (LExpr.absMulti m' ts (.const mb (.boolConst b)))
        (LMonoTy.mkArrow' .bool ts) :=
      HasTypeA_absMulti m' (.const rfl)
    have hA' : LExpr.HasTypeA Δ' (.abs m' "" (some t) (LExpr.absMulti m' ts (.const mb (.boolConst b))))
        (.arrow t (LMonoTy.mkArrow' .bool ts)) := hA
    have heq' : LExpr.denote tc op fvarVal vt bv (.app m2 g a) _ happ =
        LExpr.denote tc op fvarVal vt (.cons (LExpr.denote tc op fvarVal vt bv a t ha) bv')
          (LExpr.absMulti m' ts (.const mb (.boolConst b))) _ hbody := by
      rw [denote_app bv hg' ha happ]
      have e1 : LExpr.denote tc op fvarVal vt bv g _ hg' = LExpr.denote tc op fvarVal vt bv g _ hg :=
        rfl
      have e2 : LExpr.denote tc op fvarVal vt bv' (LExpr.absMulti m' (t :: ts)
            (.const mb (.boolConst b))) _ hA =
          LExpr.denote tc op fvarVal vt bv' (.abs m' "" (some t)
            (LExpr.absMulti m' ts (.const mb (.boolConst b)))) _ hA' := rfl
      rw [e1, heq, e2, denote_abs bv' hbody hA']
    exact denote_mkApp_const ts bv _ (.app m2 g a) as happ hbody heq' has h

/-- **At a constructor, the eliminator called with constant case functions means the
    constant of the constructor's case** in every model consistent with its evaluator. This is
    the shape of a tester's body: the eliminator at the instance whose result type is `bool`,
    with one Boolean constant per constructor. -/
theorem elimConcreteEval_ctor_interp_const [DecidableEq T.IDMeta] [Inhabited T.IDMeta]
    {tc : TyConstrInterp} {op : OpInterp tc} {block : MutualDatatype T.IDMeta}
    (hna : NoArrowDatatype block) (hu : ConstrNamesUnique block) {m : T.Metadata} {i : Nat}
    {fe : LFunc T} (hfe : (elimFuncs block m)[i]? = some fe) {F : Factory T}
    (hIC : LFunc.InterpConsistentEval tc op F fe (elimConcreteEval block i m))
    {d : LDatatype T.IDMeta} (hi : block[i]? = some d) {ci : Nat} {c : LConstr T.IDMeta}
    (hci : d.constrs[ci]? = some c) (σ : Subst) (mo mc : T.Metadata)
    {ys : List (LExpr T.mono)}
    (hys : List.Rel₂ (fun y a => LExpr.HasTypeA [] y (a.2.subst σ)) ys c.args)
    {cases : List (LExpr T.mono)}
    (hcases : List.Rel₂ (LExpr.HasTypeA []) cases ((elimCaseTypes block).map (LMonoTy.subst σ)))
    {m' mb : T.Metadata} {tys : List LMonoTy} {b : Bool}
    (hf : cases[blockConstrIdx block i ci]? = some (LExpr.absMulti m' tys (.const mb (.boolConst b))))
    (hbool : LMonoTy.subst σ fe.output = .bool) :
    let x := (LExpr.op mo c.name
      (some ((LMonoTy.mkArrow' (dataDefault d) (c.args.map Prod.snd)).subst σ))).mkApp mc ys
    let inTys := (fe.inputs.map Prod.snd).map (LMonoTy.subst σ)
    let outTy := LMonoTy.subst σ fe.output
    ∃ (h_args : List.Rel₂ (LExpr.HasTypeA []) (x :: cases) inTys),
      ∀ (vt : TyVarVal) (fvarVal : FreeVarVal T tc),
        HEq (SortDenote.applyArgs tc
          (op fe.name.name (LSort.mkArrow (outTy.substTyVars vt)
            (inTys.map (LMonoTy.substTyVars vt))))
          (denoteArgs tc op fvarVal vt .nil (x :: cases) inTys h_args)) b := by
  intro x inTys outTy
  obtain ⟨rs, _, h_args, h_res, hden⟩ :=
    elimConcreteEval_ctor_interp hna hu hfe hIC hi hci σ mo mc m hys hcases hf
  refine ⟨h_args, fun vt fvarVal => ?_⟩
  rw [← hden vt fvarVal]
  have key : ∀ τ (hτ : τ = .bool) (h1 : LExpr.HasTypeA [] ((LExpr.absMulti m' tys
      (.const mb (.boolConst b))).mkApp m (ys ++ rs)) τ),
      HEq (LExpr.denote tc op fvarVal vt .nil _ τ h1) b := by
    intro τ hτ h1
    subst hτ
    obtain ⟨L, hfL, hargs⟩ := HasTypeA_mkApp_inv m h1
    have hA : LExpr.HasTypeA [] (LExpr.absMulti m' tys (.const mb (.boolConst b)))
        (LMonoTy.mkArrow' .bool tys) := HasTypeA_absMulti m' (.const rfl)
    have hL : L = tys := LMonoTy.mkArrow'_injective_of_not_arrow
      (fun _ _ h => by simp [LMonoTy.bool, LMonoTy.arrow] at h) (HasTypeA_unique hfL hA)
    subst hL
    exact heq_of_eq (denote_mkApp_const L .nil .nil _ (ys ++ rs) hfL hA rfl hargs h1)
  exact key outTy hbool h_res

/-- The case functions of the body of the tester of `c`: for each constructor of the block, in
    order, the constant function that is `true` exactly at `c`, over the argument types of the
    constructor's case type under `elimBoolSubst`. -/
@[expose] def testerCases (block : MutualDatatype T.IDMeta) (c : LConstr T.IDMeta)
    (m : T.Metadata) : List (LExpr T.mono) :=
  (blockConstrs block).map fun p =>
    LExpr.absMulti m
      ((p.2.args.map Prod.snd ++
        p.2.args.filterMap fun a => genRecTy block (elimRetTyVars block) a.2).map
          (LMonoTy.subst (elimBoolSubst block)))
      (.const m (.boolConst (c.name.name == p.2.name.name)))

/-- **The body of a generated tester** is the eliminator, annotated at the testers' instance of
    its type (`elimInstTy_elimBoolSubst`), applied to the input and to the tester's case
    functions. -/
theorem testerFuncBody_eq [Inhabited T.IDMeta] (block : MutualDatatype T.IDMeta)
    (d : LDatatype T.IDMeta) (c : LConstr T.IDMeta) (input : LExpr T.mono) (m : T.Metadata) :
    testerFuncBody block d c input m =
      (LExpr.op m (elimFuncName d) (elimInstTy block (elimBoolSubst block) d)).mkApp
        m (input :: testerCases block c m) := by rfl

/-- The tester's case functions are typed at the case types at the testers' instance. -/
theorem testerCases_hasType (block : MutualDatatype T.IDMeta) (c : LConstr T.IDMeta)
    (m : T.Metadata) :
    List.Rel₂ (LExpr.HasTypeA []) (testerCases block c m)
      ((elimCaseTypes block).map (LMonoTy.subst (elimBoolSubst block))) := by
  rw [elimCaseTypes, List.map_map, testerCases]
  have : ∀ (l : List (Nat × LConstr T.IDMeta)), (∀ p ∈ l, p ∈ blockConstrs block) →
      List.Rel₂ (LExpr.HasTypeA [])
        (l.map fun p => LExpr.absMulti m
          ((p.2.args.map Prod.snd ++
            p.2.args.filterMap fun a => genRecTy block (elimRetTyVars block) a.2).map
              (LMonoTy.subst (elimBoolSubst block)))
          (.const m (.boolConst (c.name.name == p.2.name.name))))
        (l.map ((LMonoTy.subst (elimBoolSubst block)) ∘ fun p =>
          elimTy block (elimRetTyVars block) p.1 p.2)) := by
    intro l hl
    induction l with
    | nil => exact .nil
    | cons p l ih =>
      refine .cons ?_ (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
      obtain ⟨hlt, -⟩ := mem_blockConstrs block p.1 p.2 (hl p List.mem_cons_self)
      simp only [Function.comp]
      rw [elimTy_eq, subst_mkArrow', elimBoolSubst_retTyVar hlt]
      exact HasTypeA_absMulti m (.const rfl)
  exact this _ (fun _ h => h)

/-- The tester's case function for a constructor is a constant function to whether it is the
    tester's constructor. -/
theorem testerCases_getElem? {block : MutualDatatype T.IDMeta} {j cj : Nat}
    {dj : LDatatype T.IDMeta} {c₁ : LConstr T.IDMeta} (hj : block[j]? = some dj)
    (hcj : dj.constrs[cj]? = some c₁) (c : LConstr T.IDMeta) (m : T.Metadata) :
    ∃ tys, (testerCases block c m)[blockConstrIdx block j cj]? =
      some (LExpr.absMulti m tys (.const m (.boolConst (c.name.name == c₁.name.name)))) :=
  ⟨_, by rw [testerCases, List.getElem?_map, blockConstrs_getElem? hj hcj]; rfl⟩

end Interp

end -- public section

end Lambda
