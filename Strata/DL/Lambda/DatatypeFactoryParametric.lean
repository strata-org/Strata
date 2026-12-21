/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.Denote.EvalParametric
public import Strata.DL.Lambda.TypeFactory
import all Strata.DL.Lambda.TypeFactory
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.LExprWF
import Strata.Util.StringProps
import Strata.DL.Lambda.DatatypeFactoryWFProps
import all Strata.DL.Lambda.FactoryProps
import Strata.DL.Lambda.Denote.LExprAnnotated

/-! # The evaluators of datatype functions are parametric

A destructor or eliminator evaluates a constructor application, reading only its constructor
and passing its arguments through. Abstracting the arguments of the application, each by a fresh
free variable annotated with its type (`LExpr.spineAbs`), gives an application the evaluator
evaluates the same way, of which the original is an instance (`LExpr.spineAbs_subst`).

An eliminator's result applies a case to the application's arguments and to the recursive calls
on its recursive arguments; abstracting the cases too (`absList`) gives an evaluation of which the
original is an instance.

Key results: `LExpr.spineAbs_subst`, `datatypeGetConstr_spineAbs`,
`destructorConcreteEval_parametric`, `elimConcreteEval_parametric`,
`genBlockFactory_evalParametric`. -/

public section

namespace Lambda

variable {T : LExprParams}

/-- An application spine headed by an operator. -/
@[expose] def LExpr.OpHead : LExprM T → Prop
  | .app _ f _ => OpHead f
  | .op .. => True
  | _ => False

/-- The number of arguments of an application spine. -/
@[expose] def LExpr.spineLen : LExprM T → Nat
  | .app _ f _ => spineLen f + 1
  | _ => 0

/-- The arguments of an application spine, left to right. -/
@[expose] def LExpr.spineArgs : LExprM T → List (LExprM T)
  | .app _ f a => spineArgs f ++ [a]
  | _ => []

/-- The head of an application spine. -/
@[expose] def LExpr.spineHead : LExprM T → LExprM T
  | .app _ f _ => spineHead f
  | e => e

/-- A spine has as many arguments as its length counts. -/
theorem LExpr.spineArgs_length : ∀ (e : LExprM T), e.spineArgs.length = e.spineLen
  | .app _ f _ => by simp [spineArgs, spineLen, spineArgs_length f]
  | .const .. | .op .. | .bvar .. | .read .. | .abs .. | .quant .. | .ite .. | .eq .. => rfl

/-- **Splitting an application spine headed by an operator** gives its head and arguments. -/
theorem getLFuncCall_go_spine : ∀ (e : LExprM T) (acc : List (LExprM T)), e.OpHead →
    getLFuncCall.go e acc = (e.spineHead, e.spineArgs ++ acc)
  | .app _ (.app _ f a₁) a₂, acc, h => by
    rw [getLFuncCall.go, getLFuncCall_go_spine f _ h]
    simp [LExpr.spineHead, LExpr.spineArgs]
  | .app _ (.op _ _ _) _, acc, _ => by simp [getLFuncCall.go, LExpr.spineHead, LExpr.spineArgs]
  | .op .., acc, _ => by simp [getLFuncCall.go, LExpr.spineHead, LExpr.spineArgs]
  | .app _ (.const ..) _, _, h | .app _ (.bvar ..) _, _, h | .app _ (.read ..) _, _, h
  | .app _ (.abs ..) _, _, h | .app _ (.quant ..) _, _, h | .app _ (.ite ..) _, _, h
  | .app _ (.eq ..) _, _, h => by simp [LExpr.OpHead] at h
  | .const .., _, h | .bvar .., _, h | .read .., _, h | .abs .., _, h | .quant .., _, h
  | .ite .., _, h | .eq .., _, h => by simp [LExpr.OpHead] at h

variable [Inhabited T.IDMeta]

/-- The fresh name of the `k`-th abstracted argument. -/
@[expose] def spineName (k : Nat) : Identifier T.IDMeta := ⟨"$spine" ++ toString k, default⟩

/-- The fresh names of abstracted arguments are distinct. -/
theorem spineName_inj {j k : Nat} (h : (spineName j : Identifier T.IDMeta) = spineName k) :
    j = k := by
  simp only [spineName, Identifier.mk.injEq, String.append_right_inj] at h
  exact Nat.toString_injective h.1

/-- **An application spine with its arguments abstracted**: the `k`-th argument, from the left,
    by the fresh free variable `spineName k`, annotated with the argument's type. -/
@[expose] def LExpr.spineAbs : LExprM T → LExprM T
  | .app m f a => .app m (spineAbs f) (.read a.metadata (spineName f.spineLen) (typeCheck [] a))
  | e => e

/-- Abstracting the arguments of a spine headed by an operator keeps the operator at its head. -/
theorem LExpr.spineAbs_opHead : ∀ {e : LExprM T}, e.OpHead → e.spineAbs.OpHead
  | .app _ f _, h => spineAbs_opHead (e := f) h
  | .op .., _ => trivial
  | .const .., h | .bvar .., h | .read .., h | .abs .., h | .quant .., h | .ite .., h
  | .eq .., h => h

/-- Abstracting the arguments of a spine keeps its head. -/
theorem LExpr.spineAbs_head : ∀ (e : LExprM T), e.spineAbs.spineHead = e.spineHead
  | .app _ f _ => spineAbs_head f
  | .const .. | .op .. | .bvar .. | .read .. | .abs .. | .quant .. | .ite .. | .eq .. => rfl

/-- Abstracting the arguments of a spine keeps its length. -/
theorem LExpr.spineAbs_len : ∀ (e : LExprM T), e.spineAbs.spineLen = e.spineLen
  | .app _ f _ => by simp [spineAbs, spineLen, spineAbs_len f]
  | .const .. | .op .. | .bvar .. | .read .. | .abs .. | .quant .. | .ite .. | .eq .. => rfl

/-- The abstracted arguments of a spine are its fresh variables. -/
theorem LExpr.spineAbs_args : ∀ (e : LExprM T), e.spineAbs.spineArgs =
    (e.spineArgs.zip (List.range e.spineLen)).map fun (a, k) =>
      (.read a.metadata (spineName k) (typeCheck [] a) : LExprM T)
  | .app _ f a => by
    simp only [spineAbs, spineArgs, spineLen, spineAbs_args f, List.range_succ]
    rw [List.zip_append (by simp [spineArgs_length])]
    simp
  | .const .. | .op .. | .bvar .. | .read .. | .abs .. | .quant .. | .ite .. | .eq .. => rfl

/-- **The abstraction of a spine is an instance of it** under any substitution that gives each
    fresh variable its argument. -/
theorem LExpr.spineAbs_subst :
    ∀ (e : LExprM T) (look : Identifier T.IDMeta → Option (LExprM T)), e.OpHead →
      (∀ j (h : j < e.spineArgs.length), look (spineName j) = some e.spineArgs[j]) →
      e.spineAbs.substFvarsBy look = e
  | .app m f a, look, hh, hl => by
    have hlen := spineArgs_length f
    have ha : look (spineName f.spineLen) = some a := by
      have := hl f.spineLen (by simp [spineArgs, hlen])
      simpa [spineArgs, ← hlen] using this
    have hf : ∀ j (h : j < f.spineArgs.length), look (spineName j) = some f.spineArgs[j] := by
      intro j hj
      have := hl j (by simp [spineArgs]; omega)
      simpa [spineArgs, List.getElem_append_left hj] using this
    simp only [spineAbs, substFvarsBy_app, substFvarsBy_read_identifier, ha,
      spineAbs_subst f look hh hf]
    cases a <;> rfl
  | .op .., _, _, _ => by simp [spineAbs]
  | .const .., _, h, _ | .bvar .., _, h, _ | .read .., _, h, _ | .abs .., _, h, _
  | .quant .., _, h, _ | .ite .., _, h, _ | .eq .., _, h, _ => by simp [OpHead] at h

omit [Inhabited T.IDMeta] in
/-- Replacing an expression's root metadata by its own leaves it unchanged. -/
theorem LExpr.replaceMetadata1_self (e : LExprM T) : replaceMetadata1 e.metadata e = e := by
  cases e <;> rfl

omit [Inhabited T.IDMeta] in
/-- The arguments of a locally closed spine are locally closed. -/
theorem LExpr.spineArgs_lcAt : ∀ {e : LExprM T}, e.lcAt 0 = true → ∀ a ∈ e.spineArgs,
    a.lcAt 0 = true
  | .app _ f a, h, b, hb => by
    simp only [lcAt, Bool.and_eq_true] at h
    simp only [spineArgs, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact spineArgs_lcAt h.1 b hb
    · exact h.2
  | .const .., _, _, hb | .op .., _, _, hb | .bvar .., _, _, hb | .read .., _, _, hb
  | .abs .., _, _, hb | .quant .., _, _, hb | .ite .., _, _, hb | .eq .., _, _, hb => by
    simp [spineArgs] at hb

omit [Inhabited T.IDMeta] in
/-- A spine whose split head is an operator is headed by an operator. -/
theorem getLFuncCall_go_opHead : ∀ (e : LExprM T) (acc : List (LExprM T)) m o ty args,
    getLFuncCall.go e acc = (.op m o ty, args) → e.OpHead
  | .app _ (.app _ f a₁) a₂, acc, m, o, ty, args, h => by
    rw [getLFuncCall.go] at h
    exact getLFuncCall_go_opHead f _ m o ty args h
  | .app _ (.op _ _ _) _, _, _, _, _, _, _ => trivial
  | .op .., _, _, _, _, _, _ => trivial
  | .app _ (.const ..) _, _, _, _, _, _, h | .app _ (.bvar ..) _, _, _, _, _, _, h
  | .app _ (.read ..) _, _, _, _, _, _, h | .app _ (.abs ..) _, _, _, _, _, _, h
  | .app _ (.quant ..) _, _, _, _, _, _, h | .app _ (.ite ..) _, _, _, _, _, _, h
  | .app _ (.eq ..) _, _, _, _, _, _, h
  | .const .., _, _, _, _, _, h | .bvar .., _, _, _, _, _, h | .read .., _, _, _, _, _, h
  | .abs .., _, _, _, _, _, h | .quant .., _, _, _, _, _, h | .ite .., _, _, _, _, _, h
  | .eq .., _, _, _, _, _, h => by simp [getLFuncCall.go] at h

/-- The operators of a spine's abstraction are its head's. -/
theorem LExpr.spineAbs_opAnnots : ∀ {e : LExprM T}, e.OpHead →
    e.spineAbs.opAnnots = e.spineHead.opAnnots
  | .app _ f _, h => by simp [spineAbs, spineHead, spineAbs_opAnnots (e := f) h]
  | .op .., _ => rfl
  | .const .., h | .bvar .., h | .read .., h | .abs .., h | .quant .., h | .ite .., h
  | .eq .., h => by simp [OpHead] at h

/-- A spine headed by an operator, its arguments abstracted, has no constant. -/
theorem LExpr.spineAbs_getConsts : ∀ {e : LExprM T}, e.OpHead → e.spineAbs.getConsts = []
  | .app _ f _, h => by simp [spineAbs, spineAbs_getConsts (e := f) h]
  | .op .., _ => by simp [spineAbs]
  | .const .., h | .bvar .., h | .read .., h | .abs .., h | .quant .., h | .ite .., h
  | .eq .., h => by simp [OpHead] at h

/-- The free variables of a spine's abstraction are its fresh variables. -/
theorem LExpr.spineAbs_freeVars : ∀ {e : LExprM T}, e.OpHead → ∀ p ∈ e.spineAbs.freeVars,
    ∃ j a, e.spineArgs[j]? = some a ∧ p = (spineName j, typeCheck [] a)
  | .app _ f a, h, p, hp => by
    simp only [spineAbs, freeVars_app, freeVars_read_identifier, List.mem_append,
      List.mem_singleton] at hp
    rcases hp with hp | rfl
    · obtain ⟨j, b, hb, rfl⟩ := spineAbs_freeVars (e := f) h p hp
      exact ⟨j, b, by simp [spineArgs, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hb).1,
        hb], rfl⟩
    · exact ⟨f.spineLen, a, by simp [spineArgs, ← spineArgs_length], rfl⟩
  | .op .., _, _, hp => by simp [spineAbs] at hp
  | .const .., h, _, _ | .bvar .., h, _, _ | .read .., h, _, _ | .abs .., h, _, _
  | .quant .., h, _, _ | .ite .., h, _, _ | .eq .., h, _, _ => by simp [OpHead] at h

/-- Matching an operator on a spine's abstraction matches it on the spine, with the fresh
    variables as arguments. -/
theorem matchOp_spineAbs [BEq T.Identifier] {x : LExprM T} (hx : x.OpHead)
    (o : T.Identifier) :
    LExpr.matchOp x.spineAbs o = (LExpr.matchOp x o).map fun _ => x.spineAbs.spineArgs := by
  simp only [LExpr.matchOp, getLFuncCall, getLFuncCall_go_spine x [] hx,
    getLFuncCall_go_spine _ [] (LExpr.spineAbs_opHead hx), LExpr.spineAbs_head, List.append_nil]
  cases x.spineHead <;> simp only [Option.map_none]
  split <;> simp

/-- **Recognizing a constructor on a spine's abstraction** recognizes it on the spine, with the
    fresh variables as arguments. -/
theorem datatypeGetConstr_spineAbs [BEq T.Identifier] (d : LDatatype T.IDMeta)
    {x : LExprM T} (hx : x.OpHead) :
    datatypeGetConstr d x.spineAbs =
      (datatypeGetConstr d x).map fun p => (p.1, p.2.1, x.spineAbs.spineArgs) := by
  unfold datatypeGetConstr
  induction (List.zip d.constrs (List.range d.constrs.length)) with
  | nil => rfl
  | cons p rest ih =>
    rw [List.foldr_cons, List.foldr_cons]
    obtain ⟨c, i⟩ := p
    show (match x.spineAbs.matchOp c.name with | some args => some (c, i, args) | none => _) = _
    rw [matchOp_spineAbs hx]
    cases h : LExpr.matchOp x c.name with
    | none => simp only [h, Option.map_none]; exact ih
    | some _ => simp only [h, Option.map_some]

variable [DecidableEq T.IDMeta]

/-- The arguments a spine's abstraction stands for. -/
@[expose] def LExpr.spineLook : LExprM T → Identifier T.IDMeta → Option (LExprM T)
  | .app _ f a => fun x => if x = spineName f.spineLen then some a else spineLook f x
  | _ => fun _ => none

/-- `spineLook` gives each fresh variable its argument. -/
theorem LExpr.spineLook_name : ∀ (e : LExprM T) j (h : j < e.spineArgs.length),
    e.spineLook (spineName j) = some e.spineArgs[j]
  | .app _ f a, j, h => by
    have hlen := spineArgs_length f
    simp only [spineLook]
    by_cases hj : j = f.spineLen
    · subst hj
      simp [spineArgs, ← hlen]
    · have hj' : j < f.spineArgs.length := by
        simp [spineArgs] at h; omega
      have hne : (spineName j : Identifier T.IDMeta) ≠ spineName f.spineLen :=
        fun h => hj (spineName_inj h)
      simp only [hne, ↓reduceIte, spineLook_name f j hj', spineArgs,
        List.getElem_append_left hj']
  | .const .., _, h | .op .., _, h | .bvar .., _, h | .read .., _, h | .abs .., _, h
  | .quant .., _, h | .ite .., _, h | .eq .., _, h => by simp [spineArgs] at h

omit [Inhabited T.IDMeta] [DecidableEq T.IDMeta] in
/-- A constructor `datatypeGetConstr` recognizes is one of the datatype's, matched as an
    operator. -/
theorem datatypeGetConstr_some [BEq T.Identifier] {d : LDatatype T.IDMeta} {x : LExprM T}
    {c : LConstr T.IDMeta} {i : Nat} {a : List (LExprM T)}
    (h : datatypeGetConstr d x = some (c, i, a)) :
    c ∈ d.constrs ∧ LExpr.matchOp x c.name = some a := by
  unfold datatypeGetConstr at h
  suffices H : ∀ l : List (LConstr T.IDMeta × Nat), (∀ p ∈ l, p.1 ∈ d.constrs) →
      List.foldr (fun (p : LConstr T.IDMeta × Nat) acc => match x.matchOp p.1.name with
        | some args => some (p.1, p.2, args) | none => acc) none l = some (c, i, a) →
      c ∈ d.constrs ∧ LExpr.matchOp x c.name = some a from
    H _ (fun p hp => (List.of_mem_zip hp).1) h
  intro l
  induction l with
  | nil => intro _ h; cases h
  | cons p rest ih =>
    intro hl h
    rw [List.foldr_cons] at h
    cases hm : LExpr.matchOp x p.1.name with
    | none =>
      rw [hm] at h
      exact ih (fun q hq => hl q (.tail _ hq)) h
    | some args =>
      rw [hm] at h
      cases h
      exact ⟨hl p (.head _), hm⟩

omit [Inhabited T.IDMeta] [DecidableEq T.IDMeta] in
/-- A successful operator match splits the spine at an operator head. -/
theorem matchOp_some [BEq T.Identifier] {x : LExprM T} {o : T.Identifier}
    {a : List (LExprM T)} (h : LExpr.matchOp x o = some a) :
    ∃ m o₁ ty, x.spineHead = .op m o₁ ty ∧ (o == o₁) = true ∧ x.OpHead ∧ a = x.spineArgs := by
  simp only [LExpr.matchOp] at h
  cases hc : getLFuncCall x with | mk op args =>
  rw [hc] at h
  cases op with
  | op m o₁ ty =>
    simp only at h
    split at h
    · rename_i ho
      cases h
      simp only [getLFuncCall] at hc
      have hop := getLFuncCall_go_opHead x [] m o₁ ty a hc
      have hs := getLFuncCall_go_spine x [] hop
      rw [hc] at hs
      simp only [List.append_nil, Prod.mk.injEq] at hs
      exact ⟨m, o₁, ty, hs.1.symm, ho, hop, hs.2⟩
    · cases h
  | _ => simp at h

/-- **A destructor's evaluator is parametric** in the names outside `S`, when `S` holds the
    names of the datatype's constructors: it reads a constructor application only through its
    constructor, and returns one of its arguments. -/
theorem destructorConcreteEval_parametric [LawfulBEq T.Identifier] {d : LDatatype T.IDMeta}
    {c : LConstr T.IDMeta} {idx : Nat} {S : String → Prop}
    (hS : ∀ c' ∈ d.constrs, S c'.name.name) {args : List (LExprM T)} {r : LExprM T}
    (h : destructorConcreteEval d c idx args = some r) (hlc : ∀ a ∈ args, a.lcAt 0 = true) :
    ∃ (look : Identifier T.IDMeta → Option (LExprM T)) (args₀ : List (LExprM T))
      (r₀ : LExprM T), destructorConcreteEval d c idx args₀ = some r₀ ∧
      args = args₀.map (·.substFvarsBy look) ∧ r = r₀.substFvarsBy look ∧
      ∀ e ∈ r₀ :: args₀, (∀ p ∈ e.opAnnots, S p.1.name) ∧
        (∀ c ∈ e.getConsts, ∀ p ∈ c.dataOps, S p.1) ∧
        ∀ x tyo q, (x, tyo) ∈ e.freeVars → look x = some q →
          LExpr.lcAt 0 q = true ∧ ∀ Δ', LExpr.typeCheck Δ' q = tyo := by
  unfold destructorConcreteEval at h
  split at h
  · rename_i x
    obtain ⟨⟨c₁, i, a⟩, hg, hr⟩ := Option.bind_eq_some_iff.1 h
    simp only at hr
    split at hr
    · rename_i hname
      obtain ⟨hc₁, hm⟩ := datatypeGetConstr_some hg
      obtain ⟨m, o₁, ty, hhead, hbeq, hop, rfl⟩ := matchOp_some hm
      have hlx := hlc x (.head _)
      obtain ⟨hidx, hr'⟩ := List.getElem?_eq_some_iff.1 hr
      have hlook : ∀ j (hj : j < x.spineArgs.length), x.spineLook (spineName j) =
          some x.spineArgs[j] := x.spineLook_name
      -- The fresh variables stand for locally closed arguments at their types.
      have hfvs : ∀ e ∈ [x.spineAbs], ∀ z tyo q, (z, tyo) ∈ e.freeVars → x.spineLook z = some q →
          LExpr.lcAt 0 q = true ∧ ∀ Δ', LExpr.typeCheck Δ' q = tyo := by
        intro e he z tyo q hz hq
        simp only [List.mem_singleton] at he
        subst he
        obtain ⟨j, b, hb, hzb⟩ := LExpr.spineAbs_freeVars hop _ hz
        simp only [Prod.mk.injEq] at hzb
        obtain ⟨rfl, rfl⟩ := hzb
        obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hb
        rw [hlook j hj] at hq
        cases hq
        have hlq := LExpr.spineArgs_lcAt hlx _ (List.getElem_mem hj)
        exact ⟨hlq, fun Δ' => typeCheck_of_lcAt hlq⟩
      refine ⟨x.spineLook, [x.spineAbs], .read x.spineArgs[idx].metadata (spineName idx)
        (LExpr.typeCheck [] x.spineArgs[idx]), ?_, ?_, ?_, ?_⟩
      · simp only [destructorConcreteEval, datatypeGetConstr_spineAbs d hop, hg, Option.map_some,
          Option.bind_some, hname, ↓reduceIte, LExpr.spineAbs_args]
        have hlen := LExpr.spineArgs_length x
        have hz : (x.spineArgs.zip (List.range x.spineLen))[idx]? =
            some (x.spineArgs[idx], idx) := by
          rw [List.getElem?_eq_some_iff]
          refine ⟨by simp only [List.length_zip, List.length_range]; omega, ?_⟩
          simp
        rw [List.getElem?_map, hz]
        rfl
      · simp only [List.map_cons, List.map_nil, LExpr.spineAbs_subst x _ hop hlook]
      · simp only [LExpr.substFvarsBy_read_identifier, hlook idx hidx, LExpr.replaceMetadata1_self, hr']
      · intro e he
        rcases List.mem_cons.1 he with rfl | he
        · refine ⟨fun p hp => by simp at hp,
            fun c hc => by simp at hc, fun z tyo q hz hq => ?_⟩
          simp only [LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq] at hz
          obtain ⟨rfl, rfl⟩ := hz
          rw [hlook idx hidx] at hq
          cases hq
          have hlq := LExpr.spineArgs_lcAt hlx _ (List.getElem_mem hidx)
          exact ⟨hlq, fun Δ' => typeCheck_of_lcAt hlq⟩
        · refine ⟨fun p hp => ?_, fun c hc => ?_, hfvs e he⟩
          rotate_left
          · simp only [List.mem_singleton] at he
            subst he
            simp [LExpr.spineAbs_getConsts hop] at hc
          simp only [List.mem_singleton] at he
          subst he
          rw [LExpr.spineAbs_opAnnots hop, hhead] at hp
          simp only [LExpr.opAnnots, List.mem_map, Option.mem_toList] at hp
          obtain ⟨_, _, rfl⟩ := hp
          rw [← beq_iff_eq.1 hbeq]
          exact hS _ hc₁
    · cases hr
  · cases h

/-! ## Eliminators -/

omit [Inhabited T.IDMeta] [DecidableEq T.IDMeta] in
/-- Substitution distributes over an application to several arguments. -/
theorem LExpr.substFvarsBy_mkApp (look : Identifier T.IDMeta → Option (LExprM T))
    (m : T.Metadata) : ∀ (f : LExprM T) (args : List (LExprM T)),
    (f.mkApp m args).substFvarsBy look =
      (f.substFvarsBy look).mkApp m (args.map (·.substFvarsBy look))
  | _, [] => rfl
  | f, a :: rest => by
    simp only [mkApp, List.map_cons]
    rw [substFvarsBy_mkApp look m (.app m f a) rest, substFvarsBy_app]

omit [Inhabited T.IDMeta] [DecidableEq T.IDMeta] in
/-- Substitution goes under binders. -/
theorem LExpr.substFvarsBy_absMulti (look : Identifier T.IDMeta → Option (LExprM T))
    (m : T.Metadata) (tys : List LMonoTy) (e : LExprM T) :
    (absMulti m tys e).substFvarsBy look = absMulti m tys (e.substFvarsBy look) := by
  induction tys with
  | nil => rfl
  | cons ty rest ih => simp only [absMulti, List.foldr_cons] at ih ⊢; simp only [substFvarsBy_abs, ih]

omit [Inhabited T.IDMeta] [DecidableEq T.IDMeta] in
/-- Bound variables have nothing to substitute. -/
theorem substFvarsBy_bvars (look : Identifier T.IDMeta → Option (LExprM T))
    (m : T.Metadata) (l : List Nat) :
    (l.map (LExpr.bvar m)).map (·.substFvarsBy look) =
      (l.map (LExpr.bvar m) : List (LExprM T)) := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro _ _
  simp

omit [DecidableEq T.IDMeta] in
/-- **A recursive eliminator call commutes with substitution.** -/
theorem elimRecCall_substFvarsBy (look : Identifier T.IDMeta → Option (LExprM T))
    (block : MutualDatatype T.IDMeta) (r : LExprM T) (rty : LMonoTy)
    (xs : List (LExprM T)) (S : Option Subst) (m : T.Metadata) :
    elimRecCall block (r.substFvarsBy look) rty (xs.map (·.substFvarsBy look)) S m =
      (elimRecCall block r rty xs S m).map (·.substFvarsBy look) := by
  simp only [elimRecCall, Option.map_map]
  apply congrArg (fun g => Option.map g (findRecTy block rty))
  funext d
  simp only [Function.comp]
  split
  · rw [LExpr.substFvarsBy_mkApp]; simp
  · rw [LExpr.substFvarsBy_absMulti, LExpr.substFvarsBy_mkApp]
    simp only [List.map_cons, LExpr.substFvarsBy_mkApp, LExpr.substFvarsBy_op]
    exact congrArg (fun bs => LExpr.absMulti m _ (LExpr.mkApp m (.op m _ _)
      (LExpr.mkApp m (r.substFvarsBy look) bs :: xs.map (·.substFvarsBy look))))
      (substFvarsBy_bvars look m _).symm

omit [DecidableEq T.IDMeta] in
/-- **Recognizing a constructor of a block on a spine's abstraction** recognizes it on the
    spine, with the fresh variables as arguments and recursive arguments. -/
theorem matchConstr_spineAbs [BEq T.Identifier] (block : MutualDatatype T.IDMeta)
    {x : LExprM T} (hx : x.OpHead) :
    matchConstr block x.spineAbs = (matchConstr block x).map fun t =>
      (t.1, t.2.1, t.2.2.1, x.spineAbs.spineArgs,
        (List.zip x.spineAbs.spineArgs (t.2.2.1.args.map Prod.snd)).filter
          fun (_, ty) => isRecTy block ty) := by
  unfold matchConstr
  induction (List.zip block (List.range block.length)) with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.findSome?_cons]
    rw [datatypeGetConstr_spineAbs p.1 hx]
    cases datatypeGetConstr p.1 x with
    | none => simpa using ih
    | some t => rfl

omit [Inhabited T.IDMeta] [DecidableEq T.IDMeta] in
/-- The free variables of an application are its function's, then its arguments'. -/
theorem LExpr.freeVars_mkApp (m : T.Metadata) : ∀ (f : LExprM T) (args : List (LExprM T)),
    (f.mkApp m args).freeVars = f.freeVars ++ args.flatMap freeVars
  | _, [] => by simp [mkApp]
  | f, a :: rest => by
    simp only [mkApp, freeVars_mkApp m (.app m f a) rest, freeVars, List.flatMap_cons,
      List.append_assoc]

omit [Inhabited T.IDMeta] [DecidableEq T.IDMeta] in
/-- The operators of an application are its function's, then its arguments'. -/
theorem LExpr.opAnnots_mkApp (m : T.Metadata) : ∀ (f : LExprM T) (args : List (LExprM T)),
    (f.mkApp m args).opAnnots = f.opAnnots ++ args.flatMap opAnnots
  | _, [] => by simp [mkApp]
  | f, a :: rest => by
    simp only [mkApp, opAnnots_mkApp m (.app m f a) rest, opAnnots, List.flatMap_cons,
      List.append_assoc]

omit [Inhabited T.IDMeta] [DecidableEq T.IDMeta] in
/-- Lambdas around an expression keep its free variables. -/
theorem LExpr.freeVars_absMulti (m : T.Metadata) (tys : List LMonoTy) (e : LExprM T) :
    (absMulti m tys e).freeVars = e.freeVars := by
  induction tys with
  | nil => rfl
  | cons ty rest ih => simp only [absMulti, List.foldr_cons] at ih ⊢; simp only [freeVars, ih]

omit [Inhabited T.IDMeta] [DecidableEq T.IDMeta] in
/-- Lambdas around an expression keep its operators. -/
theorem LExpr.opAnnots_absMulti (m : T.Metadata) (tys : List LMonoTy) (e : LExprM T) :
    (absMulti m tys e).opAnnots = e.opAnnots := by
  induction tys with
  | nil => rfl
  | cons ty rest ih => simp only [absMulti, List.foldr_cons] at ih ⊢; simp only [opAnnots, ih]

omit [Inhabited T.IDMeta] [DecidableEq T.IDMeta] in
/-- The datatype `findRecTy` finds is one of the block's. -/
theorem findRecTy_mem {block : MutualDatatype T.IDMeta} (ty : LMonoTy) :
    ∀ {d : LDatatype T.IDMeta}, findRecTy block ty = some d → d ∈ block := by
  induction ty with
  | tcons n args ih =>
    intro d h
    unfold findRecTy at h
    split at h
    · rename_i t1 t2 he
      cases he
      exact ih t2 (by simp) h
    · exact List.mem_of_find?_eq_some h
  | _ => intro d h; unfold findRecTy at h; exact List.mem_of_find?_eq_some h

omit [DecidableEq T.IDMeta] in
/-- A recursive eliminator call reads the free variables of its argument and cases, and adds to
    their annotated operators only an eliminator of the block. -/
theorem elimRecCall_vars (block : MutualDatatype T.IDMeta) (r : LExprM T) (rty : LMonoTy)
    (xs : List (LExprM T)) (S : Option Subst) (m : T.Metadata) {e : LExprM T}
    (h : elimRecCall block r rty xs S m = some e) :
    (∀ p ∈ e.freeVars, p ∈ r.freeVars ∨ p ∈ xs.flatMap LExpr.freeVars) ∧
    (∀ p ∈ e.opAnnots, p ∈ r.opAnnots ∨ p ∈ xs.flatMap LExpr.opAnnots ∨
      ∃ d ∈ block, p.1 = elimFuncName d) := by
  simp only [elimRecCall, Option.map_eq_some_iff] at h
  obtain ⟨d, hd, rfl⟩ := h
  have hdm : d ∈ block := findRecTy_mem _ hd
  split <;> refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;>
    simp_all only [getBVars, List.map_reverse, LExpr.freeVars_absMulti, LExpr.freeVars_mkApp,
      LExpr.freeVars, List.flatMap_cons, List.append_assoc, List.nil_append, List.mem_append,
      List.mem_flatMap, List.mem_reverse, List.mem_map, List.mem_range, LExpr.opAnnots_absMulti,
      LExpr.opAnnots_mkApp, LExpr.opAnnots, Option.mem_toList] <;>
    first
      | (rcases hp with ⟨a, -, rfl⟩ | hp | ⟨a, ha, hp⟩
         · exact .inr (.inr ⟨d, hdm, rfl⟩)
         · exact .inl hp
         · exact .inr (.inl ⟨a, ha, hp⟩))
      | (rcases hp with hp | ⟨a, ⟨k, -, rfl⟩, hp⟩ | hp
         · exact .inl hp
         · simp at hp
         · exact .inr hp)
      | (rcases hp with ⟨a, -, rfl⟩ | hp | ⟨a, ⟨k, -, rfl⟩, hp⟩ | ⟨a, ha, hp⟩
         · exact .inr (.inr ⟨d, hdm, rfl⟩)
         · exact .inl hp
         · simp at hp
         · exact .inr (.inl ⟨a, ha, hp⟩))

omit [DecidableEq T.IDMeta] in
/-- **A list of expressions abstracted**: the `k`-th by the fresh variable `spineName (start + k)`,
    annotated with its type. -/
@[expose] def absList (start : Nat) (l : List (LExprM T)) : List (LExprM T) :=
  (l.zip (List.range' start l.length)).map fun (a, k) =>
    (.read a.metadata (spineName k) (LExpr.typeCheck [] a) : LExprM T)

omit [DecidableEq T.IDMeta] in
/-- An abstracted list has the length of the list. -/
theorem absList_length (start : Nat) (l : List (LExprM T)) :
    (absList start l).length = l.length := by
  simp [absList]

omit [DecidableEq T.IDMeta] in
/-- The `k`-th element of an abstracted list is the fresh variable of the `k`-th element. -/
theorem absList_getElem? (start : Nat) (l : List (LExprM T)) (k : Nat) (hk : k < l.length) :
    (absList start l)[k]? = some (.read l[k].metadata (spineName (start + k))
      (LExpr.typeCheck [] l[k])) := by
  have hz : (l.zip (List.range' start l.length))[k]? = some (l[k], start + k) := by
    rw [List.getElem?_eq_some_iff]
    refine ⟨by simp only [List.length_zip, List.length_range']; omega, ?_⟩
    simp
  simp only [absList, List.getElem?_map, hz]
  rfl

omit [DecidableEq T.IDMeta] in
/-- **An abstracted list is an instance of it** under a substitution that gives each fresh
    variable its element. -/
theorem absList_subst (look : Identifier T.IDMeta → Option (LExprM T)) (start : Nat)
    (l : List (LExprM T))
    (hl : ∀ k (hk : k < l.length), look (spineName (start + k)) = some l[k]) :
    (absList start l).map (·.substFvarsBy look) = l := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < l.length
  · rw [List.getElem?_map, absList_getElem? start l k hk, List.getElem?_eq_getElem hk]
    simp only [Option.map_some, LExpr.substFvarsBy_read_identifier, hl k hk, LExpr.replaceMetadata1_self]
  · rw [List.getElem?_eq_none (by simp [absList_length]; omega),
      List.getElem?_eq_none (by omega)]

omit [DecidableEq T.IDMeta] in
/-- The abstracted arguments of a spine are an abstracted list. -/
theorem LExpr.spineAbs_args_absList (e : LExprM T) :
    e.spineAbs.spineArgs = absList 0 e.spineArgs := by
  rw [spineAbs_args, absList, spineArgs_length, List.range_eq_range']

omit [DecidableEq T.IDMeta] in
/-- The free variables of an abstracted list are its fresh variables. -/
theorem absList_freeVars {start : Nat} {l : List (LExprM T)} :
    ∀ p ∈ (absList start l).flatMap LExpr.freeVars,
      ∃ k, ∃ hk : k < l.length, p = (spineName (start + k), LExpr.typeCheck [] l[k]) := by
  intro p hp
  obtain ⟨e, he, hpe⟩ := List.mem_flatMap.1 hp
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  have hk' : k < l.length := by simpa [absList_length] using hk
  have := absList_getElem? start l k hk'
  rw [List.getElem?_eq_getElem hk, Option.some.injEq] at this
  rw [this] at hpe
  simp only [LExpr.freeVars_read_identifier, List.mem_singleton] at hpe
  exact ⟨k, hk', hpe⟩

omit [DecidableEq T.IDMeta] in
/-- An abstracted list mentions no annotated operator. -/
theorem absList_opAnnots {start : Nat} {l : List (LExprM T)} :
    ∀ e ∈ absList start l, e.opAnnots = [] := by
  intro e he
  simp only [absList, List.mem_map] at he
  obtain ⟨_, _, rfl⟩ := he
  simp

omit [DecidableEq T.IDMeta] in
/-- The elements of an abstracted list have no constant. -/
theorem absList_getConsts {start : Nat} {l : List (LExprM T)} :
    ∀ e ∈ absList start l, e.getConsts = [] := by
  intro e he
  simp only [absList, List.mem_map] at he
  obtain ⟨_, _, rfl⟩ := he
  simp

omit [Inhabited T.IDMeta] [DecidableEq T.IDMeta] in
/-- The constants of an application are its function's, then its arguments'. -/
theorem LExpr.getConsts_mkApp (m : T.Metadata) : ∀ (f : LExprM T) (args : List (LExprM T)),
    (f.mkApp m args).getConsts = f.getConsts ++ args.flatMap getConsts
  | _, [] => by simp [mkApp]
  | f, a :: rest => by
    simp only [mkApp, getConsts_mkApp m (.app m f a) rest, getConsts, List.flatMap_cons,
      List.append_assoc]

omit [Inhabited T.IDMeta] [DecidableEq T.IDMeta] in
/-- Lambdas around an expression keep its constants. -/
theorem LExpr.getConsts_absMulti (m : T.Metadata) (tys : List LMonoTy) (e : LExprM T) :
    (absMulti m tys e).getConsts = e.getConsts := by
  induction tys with
  | nil => rfl
  | cons ty rest ih => simp only [absMulti, List.foldr_cons] at ih ⊢; simp only [getConsts, ih]

omit [DecidableEq T.IDMeta] in
/-- A recursive eliminator call holds the constants of its argument and cases only. -/
theorem elimRecCall_getConsts (block : MutualDatatype T.IDMeta) (r : LExprM T)
    (rty : LMonoTy) (xs : List (LExprM T)) (S : Option Subst) (m : T.Metadata)
    {e : LExprM T} (h : elimRecCall block r rty xs S m = some e) :
    ∀ c ∈ e.getConsts, c ∈ r.getConsts ∨ c ∈ xs.flatMap LExpr.getConsts := by
  simp only [elimRecCall, Option.map_eq_some_iff] at h
  obtain ⟨d, -, rfl⟩ := h
  intro c hc
  split at hc <;>
    simp_all only [getBVars, List.map_reverse, LExpr.getConsts_absMulti, LExpr.getConsts_mkApp,
      LExpr.getConsts, List.flatMap_cons, List.nil_append, List.mem_append, List.mem_flatMap,
      List.mem_reverse, List.mem_map, List.mem_range] <;>
    first
      | exact hc
      | (rcases hc with (hc | ⟨a, ⟨k, -, rfl⟩, hc⟩) | hc
         · exact .inl hc
         · simp at hc
         · exact .inr hc)

/-- The elements an abstracted list's fresh variables stand for. -/
@[expose] def absLook : Nat → List (LExprM T) → Identifier T.IDMeta → Option (LExprM T)
  | _, [], _ => none
  | start, a :: l, z => if z = spineName start then some a else absLook (start + 1) l z

/-- The fresh variable of the `k`-th element of an abstracted list stands for that element. -/
theorem absLook_name : ∀ (start : Nat) (l : List (LExprM T)) (k : Nat) (hk : k < l.length),
    absLook start l (spineName (start + k)) = some l[k]
  | _, [], _, hk => by simp at hk
  | start, a :: l, 0, _ => by simp [absLook]
  | start, a :: l, k + 1, hk => by
    have hne : (spineName (start + (k + 1)) : Identifier T.IDMeta) ≠ spineName start :=
      fun h => by have := spineName_inj h; omega
    simp only [absLook, hne, ↓reduceIte, List.getElem_cons_succ]
    rw [show start + (k + 1) = start + 1 + k by omega]
    exact absLook_name (start + 1) l k (by simp at hk; omega)

/-- A spine gives no argument to a fresh name beyond its arguments'. -/
theorem LExpr.spineLook_ge : ∀ (e : LExprM T) j, e.spineLen ≤ j →
    e.spineLook (spineName j) = none
  | .app _ f _, j, h => by
    simp only [spineLen] at h
    have hne : (spineName j : Identifier T.IDMeta) ≠ spineName f.spineLen :=
      fun h' => by have := spineName_inj h'; omega
    simp only [spineLook, hne, ↓reduceIte]
    exact spineLook_ge f j (by omega)
  | .const .., _, _ | .op .., _, _ | .bvar .., _, _ | .read .., _, _ | .abs .., _, _
  | .quant .., _, _ | .ite .., _, _ | .eq .., _, _ => rfl

omit [Inhabited T.IDMeta] [DecidableEq T.IDMeta] in
/-- A constructor a block recognizes is a constructor of one of its datatypes, recognized by it,
    with the arguments' recursive ones. -/
theorem matchConstr_some [BEq T.Identifier] {block : MutualDatatype T.IDMeta} {x : LExprM T}
    {dt ci : Nat} {c : LConstr T.IDMeta} {a : List (LExprM T)}
    {recs : List (LExprM T × LMonoTy)}
    (h : matchConstr block x = some (dt, ci, c, a, recs)) :
    ∃ d ∈ block, datatypeGetConstr d x = some (c, ci, a) ∧
      recs = (List.zip a (c.args.map Prod.snd)).filter fun (_, ty) => isRecTy block ty := by
  unfold matchConstr at h
  obtain ⟨⟨d, k⟩, hmem, hd⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨⟨c', ci', a'⟩, hg, he⟩ := Option.map_eq_some_iff.1 hd
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl, rfl, rfl, rfl⟩ := he
  exact ⟨d, (List.of_mem_zip hmem).1, hg, rfl⟩

/-- **An eliminator's evaluator is parametric** in the names outside `S`, when `S` holds the
    names of the block's constructors: it reads a constructor application only through its
    constructor, and builds its result from the application's arguments and its cases. -/
theorem elimConcreteEval_parametric [LawfulBEq T.Identifier] {block : MutualDatatype T.IDMeta}
    {dtIdx : Nat} {m : T.Metadata} {S : String → Prop}
    (hS : ∀ d ∈ block, ∀ c ∈ d.constrs, S c.name.name)
    (hE : ∀ d ∈ block, S (elimFuncName d).name)
    {md : T.Metadata} {opTy : Option LMonoTy} {args : List (LExprM T)} {r : LExprM T}
    (h : elimConcreteEval block dtIdx m md opTy args = some r)
    (hlc : ∀ a ∈ args, a.lcAt 0 = true) :
    ∃ (look : Identifier T.IDMeta → Option (LExprM T)) (args₀ : List (LExprM T))
      (r₀ : LExprM T), elimConcreteEval block dtIdx m md opTy args₀ = some r₀ ∧
      args = args₀.map (·.substFvarsBy look) ∧ r = r₀.substFvarsBy look ∧
      ∀ e ∈ r₀ :: args₀, (∀ p ∈ e.opAnnots, S p.1.name) ∧
        (∀ c ∈ e.getConsts, ∀ p ∈ c.dataOps, S p.1) ∧
        ∀ x tyo q, (x, tyo) ∈ e.freeVars → look x = some q →
          LExpr.lcAt 0 q = true ∧ ∀ Δ', LExpr.typeCheck Δ' q = tyo := by
  unfold elimConcreteEval at h
  split at h
  · cases h
  rename_i hlen
  split at h
  · rename_i x xs
    split at h
    · rename_i dt ci c a recs hmc
      split at h
      · cases h
      rename_i hidx
      let Sx := elimCallSubst block opTy dtIdx
      obtain ⟨f, hf, hr⟩ := Option.bind_eq_some_iff.1 h
      simp only [Option.some.injEq] at hr
      subst hr
      obtain ⟨d, hd, hg, rfl⟩ := matchConstr_some hmc
      obtain ⟨hc, hm⟩ := datatypeGetConstr_some hg
      obtain ⟨mh, o₁, ty, hhead, hbeq, hop, rfl⟩ := matchOp_some hm
      -- The abstraction: the constructor's arguments, then the cases, by fresh variables.
      let n := x.spineLen
      let look : Identifier T.IDMeta → Option (LExprM T) :=
        fun z => (x.spineLook z).or (absLook n xs z)
      have hlook₁ : ∀ j (hj : j < x.spineArgs.length), look (spineName j) =
          some x.spineArgs[j] := by
        intro j hj; simp only [look, x.spineLook_name j hj, Option.some_or]
      have hlook₂ : ∀ k (hk : k < xs.length), look (spineName (n + k)) = some xs[k] := by
        intro k hk
        simp only [look, x.spineLook_ge (n + k) (by omega), Option.none_or]
        exact absLook_name n xs k hk
      have hlx := hlc x (.head _)
      obtain ⟨hg', hf'⟩ := List.getElem?_eq_some_iff.1 hf
      let g := blockConstrIdx block dtIdx ci
      let xs₀ := absList n xs
      let a₀ := x.spineAbs.spineArgs
      let recs₀ := (List.zip a₀ (c.args.map Prod.snd)).filter fun (_, ty) => isRecTy block ty
      let f₀ : LExprM T := .read xs[g].metadata (spineName (n + g)) (LExpr.typeCheck [] xs[g])
      have hxs₀ : xs₀.map (·.substFvarsBy look) = xs := absList_subst look n xs hlook₂
      have ha₀ : a₀.map (·.substFvarsBy look) = x.spineArgs := by
        simp only [a₀, LExpr.spineAbs_args_absList]
        exact absList_subst look 0 _ (fun j hj => by rw [Nat.zero_add]; exact hlook₁ j hj)
      have hf₀ : f₀.substFvarsBy look = f := by
        simp only [f₀, LExpr.substFvarsBy_read_identifier, hlook₂ g hg', LExpr.replaceMetadata1_self]
        exact hf'
      have hrecs : (recs₀.filterMap fun (r', rty) => elimRecCall block r' rty xs₀ Sx m).map
          (·.substFvarsBy look) =
          ((List.zip x.spineArgs (c.args.map Prod.snd)).filter
            fun (_, ty) => isRecTy block ty).filterMap
            fun (r', rty) => elimRecCall block r' rty xs Sx m := by
        rw [List.map_filterMap]
        have hfun : (fun t : LExprM T × LMonoTy =>
            ((fun (r', rty) => elimRecCall block r' rty xs₀ Sx m) t).map
              (fun e : LExprM T => e.substFvarsBy look)) =
            fun t => (fun (r', rty) => elimRecCall block r' rty xs Sx m)
              (t.1.substFvarsBy look, t.2) := by
          funext ⟨r', rty⟩
          simp only
          rw [← elimRecCall_substFvarsBy, hxs₀]
        rw [hfun]
        conv => rhs; rw [← ha₀, List.zip_map_left, List.filter_map, List.filterMap_map]
        rfl
      refine ⟨look, x.spineAbs :: xs₀, f₀.mkApp m (a₀ ++ recs₀.filterMap
        fun (r', rty) => elimRecCall block r' rty xs₀ Sx m), ?_, ?_, ?_, ?_⟩
      · have hlen₀ : ((x.spineAbs :: xs₀).length != blockConstrCount block + 1) = false := by
          simpa [xs₀, absList_length] using hlen
        simp only [elimConcreteEval, hlen₀, Bool.false_eq_true, ↓reduceIte,
          matchConstr_spineAbs block hop, hmc, Option.map_some, hidx]
        rw [absList_getElem? n xs g hg']
        rfl
      · simp only [List.map_cons, LExpr.spineAbs_subst x look hop hlook₁, hxs₀]
      · rw [LExpr.substFvarsBy_mkApp, List.map_append, ha₀, hf₀, hrecs]
      · -- The abstraction's variables stand for locally closed expressions at their types.
        have hA₁ : ∀ p ∈ a₀.flatMap LExpr.freeVars, ∃ j, ∃ hj : j < x.spineArgs.length,
            p = (spineName j, LExpr.typeCheck [] x.spineArgs[j]) := by
          intro p hp
          simp only [a₀, LExpr.spineAbs_args_absList] at hp
          obtain ⟨j, hj, rfl⟩ := absList_freeVars p hp
          exact ⟨j, hj, by rw [Nat.zero_add]⟩
        have hOK : ∀ p, (p ∈ a₀.flatMap LExpr.freeVars ∨ p ∈ xs₀.flatMap LExpr.freeVars) →
            ∀ q, look p.1 = some q → LExpr.lcAt 0 q = true ∧ ∀ Δ', LExpr.typeCheck Δ' q = p.2 := by
          intro p hp q hq
          rcases hp with hp | hp
          · obtain ⟨j, hj, rfl⟩ := hA₁ p hp
            rw [hlook₁ j hj] at hq
            cases hq
            have hlq := LExpr.spineArgs_lcAt hlx _ (List.getElem_mem hj)
            exact ⟨hlq, fun Δ' => typeCheck_of_lcAt hlq⟩
          · obtain ⟨k, hk, rfl⟩ := absList_freeVars p hp
            rw [hlook₂ k hk] at hq
            cases hq
            have hlq := hlc _ (.tail _ (List.getElem_mem hk))
            exact ⟨hlq, fun Δ' => typeCheck_of_lcAt hlq⟩
        have hf₀mem : f₀ ∈ xs₀ := by
          have := absList_getElem? n xs g hg'
          exact List.mem_of_getElem? this
        have hrecsub : ∀ t ∈ recs₀, t.1 ∈ a₀ := by
          intro t ht
          exact (List.of_mem_zip (List.mem_filter.1 ht).1).1
        intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | rfl | he
        · -- The abstracted result: only eliminators of the block, the abstraction's variables.
          refine ⟨fun p hp => ?_, fun c hcst p _ => ?_, fun z tyo q hz hq => hOK (z, tyo) ?_ q hq⟩
          · rw [LExpr.opAnnots_mkApp, List.flatMap_append] at hp
            simp only [List.mem_append, List.mem_flatMap] at hp
            rcases hp with hp | ⟨b, hb, hp⟩ | ⟨b, hb, hp⟩
            · simp [f₀] at hp
            · simp only [a₀, LExpr.spineAbs_args_absList] at hb
              simp [absList_opAnnots b hb] at hp
            · obtain ⟨t, ht, hbt⟩ := List.mem_filterMap.1 hb
              rcases (elimRecCall_vars block t.1 t.2 xs₀ _ m hbt).2 p hp with
                hp' | hp' | ⟨d', hd', he'⟩
              · have := hrecsub t ht
                simp only [a₀, LExpr.spineAbs_args_absList] at this
                simp [absList_opAnnots _ this] at hp'
              · obtain ⟨b', hb', hp''⟩ := List.mem_flatMap.1 hp'
                simp [absList_opAnnots _ hb'] at hp''
              · rw [he']; exact hE d' hd'
          · exfalso
            rw [LExpr.getConsts_mkApp, List.flatMap_append] at hcst
            simp only [List.mem_append, List.mem_flatMap] at hcst
            rcases hcst with hcst | ⟨b, hb, hcst⟩ | ⟨b, hb, hcst⟩
            · simp [f₀] at hcst
            · simp only [a₀, LExpr.spineAbs_args_absList] at hb
              simp [absList_getConsts b hb] at hcst
            · obtain ⟨t, ht, hbt⟩ := List.mem_filterMap.1 hb
              rcases elimRecCall_getConsts block t.1 t.2 xs₀ _ m hbt c hcst with hc' | hc'
              · have := hrecsub t ht
                simp only [a₀, LExpr.spineAbs_args_absList] at this
                simp [absList_getConsts _ this] at hc'
              · obtain ⟨b', hb', hc''⟩ := List.mem_flatMap.1 hc'
                simp [absList_getConsts _ hb'] at hc''
          · rw [LExpr.freeVars_mkApp, List.flatMap_append] at hz
            simp only [List.mem_append] at hz
            rcases hz with hz | hz | hz
            · exact .inr (List.mem_flatMap.2 ⟨f₀, hf₀mem, hz⟩)
            · exact .inl hz
            · obtain ⟨b, hb, hzb⟩ := List.mem_flatMap.1 hz
              obtain ⟨t, ht, hbt⟩ := List.mem_filterMap.1 hb
              rcases (elimRecCall_vars block t.1 t.2 xs₀ _ m hbt).1 _ hzb with hz' | hz'
              · exact .inl (List.mem_flatMap.2 ⟨t.1, hrecsub t ht, hz'⟩)
              · exact .inr hz'
        · -- The abstracted constructor application.
          refine ⟨fun p hp => ?_, fun c hc' => by simp [LExpr.spineAbs_getConsts hop] at hc',
            fun z tyo q hz hq => ?_⟩
          · rw [LExpr.spineAbs_opAnnots hop, hhead] at hp
            simp only [LExpr.opAnnots, List.mem_map, Option.mem_toList] at hp
            obtain ⟨_, _, rfl⟩ := hp
            rw [← beq_iff_eq.1 hbeq]
            exact hS d hd c hc
          · obtain ⟨j, b, hb, hzb⟩ := LExpr.spineAbs_freeVars hop _ hz
            obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hb
            simp only [Prod.mk.injEq] at hzb
            obtain ⟨rfl, rfl⟩ := hzb
            rw [hlook₁ j hj] at hq
            cases hq
            have hlq := LExpr.spineArgs_lcAt hlx _ (List.getElem_mem hj)
            exact ⟨hlq, fun Δ' => typeCheck_of_lcAt hlq⟩
        · -- An abstracted case.
          refine ⟨fun p hp => by simp [absList_opAnnots e he] at hp,
            fun c hc' => by simp [absList_getConsts e he] at hc',
            fun z tyo q hz hq => hOK (z, tyo) (.inr (List.mem_flatMap.2 ⟨e, he, hz⟩)) q hq⟩
    · cases h
  · cases h

/-! ## The functions a block generates -/

omit [DecidableEq T.IDMeta] in
/-- The eliminators of a block evaluate by `elimConcreteEval`, each at its datatype's index. -/
theorem elimFuncs_concreteEval [BEq T.Identifier] {block : MutualDatatype T.IDMeta}
    {m : T.Metadata} {g : LFunc T} (hg : g ∈ elimFuncs block m) :
    ∃ dtIdx, g.concreteEval = elimConcreteEval block dtIdx m := by
  unfold elimFuncs at hg
  simp only [List.mem_mapIdx] at hg
  obtain ⟨i, _, rfl⟩ := hg
  exact ⟨i, rfl⟩

omit [DecidableEq T.IDMeta] in
/-- The destructors of a constructor evaluate by `destructorConcreteEval`. -/
theorem destructors_concreteEval [BEq T.Identifier] [Inhabited T.Metadata]
    {d : LDatatype T.IDMeta} {c : LConstr T.IDMeta} {g : LFunc T}
    (hg : g ∈ destructorFuncs d c ∨ g ∈ unsafeDestructorFuncs d c) :
    ∃ i, g.concreteEval = some fun _ _ => destructorConcreteEval d c i := by
  simp only [destructorFuncs, unsafeDestructorFuncs, List.mem_mapIdx] at hg
  rcases hg with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;> exact ⟨i, rfl⟩

/-- **The evaluators of the functions a block generates are parametric** in the names outside
    `S`, when `S` holds the names of the block's constructors: only eliminators and destructors
    have evaluators. -/
theorem genBlockFactory_evalParametric [LawfulBEq T.Identifier] [Inhabited T.Metadata]
    [Std.ToFormat T.IDMeta] {block : MutualDatatype T.IDMeta} {fac : Factory T}
    (hgen : genBlockFactory block = .ok fac) {S : String → Prop}
    (hS : ∀ d ∈ block, ∀ c ∈ d.constrs, S c.name.name)
    (hE : ∀ d ∈ block, S (elimFuncName d).name) :
    ∀ fn ∈ fac.toArray, fn.EvalParametric S := by
  intro fn hfn ceval hce md opTy args r h hlc
  rcases mem_genBlockFactory hgen hfn with
    helim | ⟨d, hd, c, hc, hcf⟩ | ⟨d, hd, c, hc, hcf⟩ | ⟨d, hd, c, hc, hcf⟩ | ⟨d, hd, c, hc, hcf⟩
  · obtain ⟨i, hi⟩ := elimFuncs_concreteEval helim
    rw [hi] at hce
    cases hce
    obtain ⟨look, args₀, r₀, h1, h2, h3, h4⟩ := elimConcreteEval_parametric hS hE h hlc
    exact ⟨look, args₀, r₀, h1, h2, h3, fun e he => ⟨(h4 e he).1, (h4 e he).2.2⟩⟩
  · rw [hcf] at hce; cases hce
  · rw [hcf] at hce; cases hce
  · obtain ⟨i, hi⟩ := destructors_concreteEval (Or.inl hcf)
    rw [hi] at hce
    cases hce
    obtain ⟨look, args₀, r₀, h1, h2, h3, h4⟩ := destructorConcreteEval_parametric (hS d hd) h hlc
    exact ⟨look, args₀, r₀, h1, h2, h3, fun e he => ⟨(h4 e he).1, (h4 e he).2.2⟩⟩
  · obtain ⟨i, hi⟩ := destructors_concreteEval (Or.inr hcf)
    rw [hi] at hce
    cases hce
    obtain ⟨look, args₀, r₀, h1, h2, h3, h4⟩ := destructorConcreteEval_parametric (hS d hd) h hlc
    exact ⟨look, args₀, r₀, h1, h2, h3, fun e he => ⟨(h4 e he).1, (h4 e he).2.2⟩⟩

end Lambda

end -- public section
