/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.TreeRun.Names
public import Strata.Transform.PassiveVCOverapproxSpec
import all Strata.Languages.Core.PathExplorer.TreeRun.Step
import all Strata.Languages.Core.PathExplorer.TreeRun.Names
import all Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Imperative.InterpreterConfig
import all Strata.DL.Imperative.Interpreter
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer.RefSimStructured
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerFresh
import all Strata.Languages.Core.SymExec
import all Strata.Languages.Core.SymExecProps
import Strata.Languages.Core.PathExplorerProps
import Strata.Languages.Core.PathExplorer.Triple
import Strata.DL.Lambda.Denote.LExprDenoteCongr

/-! # The path explorer keeps its symbolic stores and definitions typed: one step

A path of the path explorer binds each program variable to a symbolic term and records
definitions of symbols. Under a factory meeting the conditions of evaluator soundness, a command
step from a store typed at the variables' declared types (`StoreT`) keeps it typed and records
only definitions whose value has the annotated type of its symbol (`DefTy`). It also keeps the
memo sound for the path's definitions and, when each `assume`'s condition is Boolean with typed
annotations (`CmdCondTyped`), every entry of the path condition Boolean (`PathT`).
The store a run of a procedure starts from is typed by the procedure's declared types
(`procStartStore_typed`), and, when none of the procedure's names could be a symbol's
(`ProcNamesFree`), neither a formal nor its `old` name is (`tKeys_procTypes`). These and the
logic of typed path states (`Ft`), the triple over `ForkM`, are private.
-/

namespace Core.SymExec

open Imperative Lambda
open ForkM (Triple)

public section

/-- **`symEval` keeps typing**: under a factory meeting the conditions of evaluator
    soundness and a store well formed for evaluation, `symEval` of a term of type `τ` with
    consistent operator annotations, annotated by the store's type map, gives a term with the
    same three properties. -/
private theorem symEval_wf {c : ExploreCfg} {F : Lambda.Factory CoreLParams} {σ : RStore Expression}
    {e v : Expression.Expr} {τ : LMonoTy} (hF : Lambda.FactoryG.EvalSoundWF F)
    (hEnvWF : Lambda.Env.StepWF F σ) (h₁ : LExpr.HasTypeA [] e τ) (hOps : OpsConsistent F e)
    (hA : fvars_annotated_by hEnvWF.typed.tyMap e) (hv : symEval c F σ e = some v) :
    LExpr.HasTypeA [] v τ ∧ OpsConsistent F v ∧ fvars_annotated_by hEnvWF.typed.tyMap v := by
  unfold symEval at hv
  split at hv
  · cases hv
    exact eval_wf c.simpFuel hF hEnvWF h₁ hOps hA
  · cases hv

/-! ## Typed path states -/

/-- A definition whose symbol is an annotated free variable and whose value has the symbol's
    annotated type. -/
@[expose] def DefTy (d : Def) : Prop :=
  ∃ m x τ, d.sym = .read m x (some τ) ∧ LExpr.HasTypeA [] d.value τ

/-- Every symbol the memo records for a type has that type. -/
private def MemoTy (m : Memo) : Prop :=
  ∀ h ty v t, (ty, v, t) ∈ m.getD h [] → LExpr.HasTypeA [] t ty

/-- The definitions of a path state, and those of the obligations it recorded, are `DefTy`; its
    memo is `MemoTy` and records only its definitions (`MemoSound`); and every entry of its path
    condition is Boolean. -/
private structure PathT (st : PathState) : Prop where
  defs : ∀ d ∈ st.defs, DefTy d
  segment : ∀ o ∈ st.segment, ∀ d ∈ o.defs, DefTy d
  memo : MemoTy st.memo
  memoSound : MemoSound st.memo st.defs
  pc : ∀ p ∈ st.pc, LExpr.HasTypeA [] p.2.1 .bool

/-- A path state with no definitions, obligations, memo or path condition is `PathT`. -/
private theorem PathT.start {st : PathState} (hdefs : st.defs = []) (hseg : st.segment = [])
    (hmemo : st.memo = {}) (hpc : st.pc = []) : PathT st where
  defs d hd := by rw [hdefs] at hd; cases hd
  segment o ho := by rw [hseg] at ho; cases ho
  memo _ _ _ _ h := by rw [hmemo] at h; simp [Std.TreeMap.getD_emptyc] at h
  memoSound := by rw [hmemo]; exact MemoSound.empty _
  pc p hp := by rw [hpc] at hp; cases hp

/-- A symbol the memo records for a value at a type has that type. -/
private theorem MemoTy.find? {m : Memo} (h : MemoTy m) {ty : LMonoTy} {v t : Expression.Expr}
    (hf : m.find? ty v = some t) : LExpr.HasTypeA [] t ty := by
  unfold Memo.find? at hf
  obtain ⟨⟨ty', v', t'⟩, hfind, rfl⟩ := Option.map_eq_some_iff.mp hf
  have hmem := List.mem_of_find?_eq_some hfind
  have hp := List.find?_some hfind
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  rw [← hp.1]
  exact h _ _ _ _ hmem

/-- Recording a symbol of the type it is recorded for keeps `MemoTy`. -/
private theorem MemoTy.insert {m : Memo} (h : MemoTy m) {ty : LMonoTy} {v t : Expression.Expr}
    (ht : LExpr.HasTypeA [] t ty) : MemoTy (m.insert ty v t) := by
  intro k ty' v' t' hm
  simp only [Memo.insert, Std.TreeMap.getD_insert] at hm
  split at hm
  · rcases List.mem_cons.mp hm with he | hm
    · cases he; exact ht
    · exact h _ _ _ _ hm
  · exact h _ _ _ _ hm

/-- Replacing subterms by symbols of `DefTy` definitions (`Replaced`) keeps the type a term
    checks at. -/
private theorem Replaced.typeCheck_eq {defs : List Def} (hd : ∀ d ∈ defs, DefTy d) :
    ∀ {e e' : Expression.Expr}, Replaced defs e e' →
      LExpr.typeCheck [] e' = LExpr.typeCheck [] e
  | _, _, .refl _ => rfl
  | _, _, .sym hr ⟨v, i, hmem, hb⟩ => by
    obtain ⟨m, x, τ, hs, hv⟩ := hd _ hmem
    simp only at hs hv
    rw [← Replaced.typeCheck_eq hd hr, ← LExpr.beq_typeCheck hb,
      (LExpr.HasTypeA_iff_typeCheck _ _ _).1 hv, hs]
    exact (LExpr.HasTypeA_iff_typeCheck _ _ _).1
      (.read (by intro c hc; simp [Lambda.LocShape.children_identifier] at hc))
  | _, _, .app hf ha => by
    simp only [LExpr.typeCheck_app_eqn, Replaced.typeCheck_eq hd hf, Replaced.typeCheck_eq hd ha]
  | _, _, .ite hc ht hf => by
    simp only [LExpr.typeCheck_ite_eqn, Replaced.typeCheck_eq hd hc, Replaced.typeCheck_eq hd ht,
      Replaced.typeCheck_eq hd hf]
  | _, _, .eq hx hy => by
    simp only [LExpr.typeCheck_eq_eqn, Replaced.typeCheck_eq hd hx, Replaced.typeCheck_eq hd hy]

/-- Rewriting a term over a path's named values (`Memo.rewrite`) keeps its type, when the memo is
    sound for the path's definitions and they are `DefTy`. -/
private theorem rewrite_hasTypeA {m : Memo} {defs : List Def} (hm : MemoSound m defs)
    (hd : ∀ d ∈ defs, DefTy d) {e : Expression.Expr} {τ : LMonoTy}
    (he : LExpr.HasTypeA [] e τ) : LExpr.HasTypeA [] (m.rewrite e) τ := by
  rw [LExpr.HasTypeA_iff_typeCheck] at he ⊢
  rw [Replaced.typeCheck_eq hd (Memo.rewrite_replaced hm e)]
  exact he

/-- The negation of a Boolean term is Boolean. -/
private theorem negate_hasTypeA {e : Expression.Expr} (h : LExpr.HasTypeA [] e .bool) :
    LExpr.HasTypeA [] (negate e) .bool := by
  rw [LExpr.HasTypeA_iff_typeCheck] at h ⊢
  simp [negate, LExpr.typeCheck_ite_eqn, h, Core.false, Core.true, LExpr.boolConst]
  rfl

/-! ## A logic of typed path states

Within a step, the declared types of a path (`PathState.types`) do not change; `Ft` states that
of a computation, with a postcondition on its values. -/

section Typed

variable {c : ExploreCfg} {T : Std.TreeMap CoreIdent LMonoTy identCmp}

/-- Outcomes of `x` keep the declared types `T` and `PathT`, and their values satisfy `Q`: the
    triple `ForkM.Triple` with these as the invariant. -/
private abbrev Ft {α : Type} (c : ExploreCfg) (T : Std.TreeMap CoreIdent LMonoTy identCmp)
    (x : ForkM α) (Q : α → Prop) : Prop :=
  ForkM.Triple c (fun st => st.types = T ∧ PathT st) (fun _ _ => True) (fun _ => True) x
    (fun a _ => Q a)

/-- `choose` gives the symbol at the counter, of the monotype of the type it is asked for. -/
private theorem ft_choose (name : String) (F : Lambda.Factory CoreLParams) (σ : RStore Expression)
    (ty : Expression.Ty) :
    Ft c T (@InterpEffects.choose Expression (symLang c) ForkM (forkEffects c name) F σ ty)
      (fun a => ∃ mty, ty.toMonoType? = some mty ∧ LExpr.HasTypeA [] a mty) :=
  Triple.choose _ _ _ _ fun _ _ ⟨ht, hs⟩ mty hmty =>
    ⟨⟨ht, hs.defs, hs.segment, hs.memo, hs.memoSound, hs.pc⟩, trivial, mty, hmty, by
      rw [mkSym_eq]
      exact .read (by intro c hc; simp [Lambda.LocShape.children_identifier] at hc)⟩

/-- Emitting an event whose `assume` condition evaluates to a Boolean term keeps the types and
    `PathT`. -/
private theorem ft_emit (name : String) (ev : @IEvent Expression (symLang c))
    (hev : ∀ arg, ev = .assume arg → ∀ v, symEval c arg.factory arg.store arg.expr = some v →
      LExpr.HasTypeA [] v .bool) :
    Ft c T (@InterpEffects.emit Expression (symLang c) ForkM (forkEffects c name) ev)
      (fun _ => True) := by
  have hc : ∀ arg, Ft c T (evalCond arg) (fun _ => True) := fun _ =>
    Triple.evalCond _ fun _ _ _ _ _ => trivial
  have hr : ∀ k arg v, Ft c T (record k arg v) (fun _ => True) := fun _ _ _ =>
    Triple.record _ _ _ fun _ _ ⟨ht, hs⟩ o _ _ _ hd =>
      ⟨⟨ht, hs.defs, fun ob hob => by
        rcases List.mem_cons.1 hob with rfl | hob
        · exact hd ▸ hs.defs
        · exact hs.segment ob hob, hs.memo, hs.memoSound, hs.pc⟩, trivial, trivial⟩
  cases ev with
  | assume arg =>
    have hcv : Ft c T (evalCond arg) (fun v => LExpr.HasTypeA [] v .bool) :=
      Triple.evalCond _ fun _ _ _ v hv => hev arg rfl v hv
    exact hcv.bindV fun v hvt => Triple.assumeCond _ v _ (fun _ _ _ => trivial)
      fun _ _ ⟨ht, hs⟩ => ⟨⟨ht, hs.defs, hs.segment, hs.memo, hs.memoSound, fun p hp => by
        rcases List.mem_cons.1 hp with rfl | hp
        · exact rewrite_hasTypeA hs.memoSound hs.defs hvt
        · exact hs.pc p hp⟩, trivial, trivial⟩
  | assert arg | check arg => exact (hc arg).bindV fun v _ => hr _ arg v
  | cover arg => exact (hc arg).bindV fun v _ => hr _ arg v

/-- Branching on a Boolean guard keeps the types and `PathT`. -/
private theorem ft_branch (F : Lambda.Factory CoreLParams) (σ : RStore Expression)
    (g : Expression.Expr) (hg : LExpr.HasTypeA [] g .bool) :
    Ft c T (@InterpEffects.branch Expression (symLang c) ForkM (forkEffects c) _ F σ g)
      (fun _ => True) :=
  Triple.branch _ _ _ (fun _ _ _ _ => trivial) fun _ _ ⟨ht, hs⟩ _ e _ he =>
    ⟨⟨ht, hs.defs, hs.segment, hs.memo, hs.memoSound, fun p hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · have hr := rewrite_hasTypeA hs.memoSound hs.defs hg
        rcases he with rfl | rfl
        · exact hr
        · exact negate_hasTypeA hr
      · exact hs.pc p hp⟩, trivial, trivial⟩

/-- Naming a value of the declared type of `x` gives a term of that type. -/
private theorem ft_nameValue (x : CoreIdent) (v : Expression.Expr)
    (hv : ∀ τ, T[x]? = some τ → LExpr.HasTypeA [] v τ) :
    Ft c T (nameValue x v) (fun a => ∀ τ, T[x]? = some τ → LExpr.HasTypeA [] a τ) := by
  refine Triple.nameValue x v (fun _ _ _ => hv) (fun st ty t _ ⟨ht, hs⟩ hty hf τ hτ => ?_)
    fun st ty _ ⟨ht, hs⟩ hty _ => ?_
  · subst ht
    rw [hty] at hτ
    cases hτ
    exact hs.memo.find? hf
  · subst ht
    have hvt := hv ty hty
    refine ⟨⟨rfl, fun d hd => ?_, hs.segment, hs.memo.insert (by
        rw [mkSym_eq]
        exact .read (by intro c hc; simp [Lambda.LocShape.children_identifier] at hc)),
      (hs.memoSound.mono fun d hd => List.mem_cons_of_mem _ hd).insert ⟨_, List.mem_cons_self⟩,
      hs.pc⟩,
      trivial, fun τ hτ => ?_⟩
    · rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨_, _, _, mkSym_eq _ _ _ _, hvt⟩
      · exact hs.defs d hd
    · rw [hty] at hτ
      cases hτ
      rw [mkSym_eq]
      exact .read (by intro c hc; simp [Lambda.LocShape.children_identifier] at hc)

end Typed

/-! ## Typed stores -/

/-- Every term the store holds has the declared type of its variable. -/
@[expose] def StoreT (T : Std.TreeMap CoreIdent LMonoTy identCmp) (σ : RStore Expression) :
    Prop :=
  ∀ x t, σ x = some t → ∃ τ, T[x]? = some τ ∧ LExpr.HasTypeA [] t τ

/-- Every free-variable occurrence of `e` is annotated, with the declared type of its variable
    when the variable has one. -/
@[expose] def ExprAnnTyped (T : Std.TreeMap CoreIdent LMonoTy identCmp) (e : Expression.Expr) :
    Prop :=
  ∀ y τ?, (y, τ?) ∈ e.freeVars → ∃ τy, τ? = some τy ∧ ∀ τ', T[y]? = some τ' → τy = τ'

/-- The type map of the declared types reads as they do. -/
private theorem find?_toList (T : Std.TreeMap CoreIdent LMonoTy identCmp) (x : CoreIdent) :
    Map.find? T.toList x = T[x]? := by
  have hkey : ∀ (l : List (CoreIdent × LMonoTy)),
      l.Pairwise (fun a b => ¬ identCmp a.1 b.1 = .eq) → ∀ v, (x, v) ∈ l →
        Map.find? l x = some v := by
    intro l
    induction l with
    | nil => intro _ v h; cases h
    | cons p l ih =>
      intro hp v hv
      obtain ⟨a, b⟩ := p
      simp only [Map.find?]
      rcases List.mem_cons.1 hv with h | h
      · cases h; simp
      · split
        · rename_i hax
          subst hax
          exact absurd (Std.ReflCmp.compare_self (cmp := identCmp))
            ((List.pairwise_cons.1 hp).1 (a, v) h)
        · exact ih (List.pairwise_cons.1 hp).2 v h
  cases h : T[x]? with
  | some v =>
    exact hkey _ Std.TreeMap.distinct_keys_toList v
      (Std.TreeMap.mem_toList_iff_getElem?_eq_some.2 h)
  | none =>
    cases hf : Map.find? T.toList x with
    | none => rfl
    | some w =>
      have := Std.TreeMap.mem_toList_iff_getElem?_eq_some.1 (Map.find?_mem _ _ _ hf)
      rw [h] at this; cases this

/-- `ExprAnnTyped` is annotation by the type map of the declared types. -/
private theorem annotated_of_annT {T : Std.TreeMap CoreIdent LMonoTy identCmp}
    {e : Expression.Expr} (h : ExprAnnTyped T e) :
    fvars_annotated_by (T := CoreLParams) T.toList e :=
  annotated_of_freeVars fun y τ? hy => by
    obtain ⟨τy, rfl, hτ⟩ := h y τ? hy
    exact ⟨τy, rfl, fun s hs => hτ s (by rw [← find?_toList]; exact hs)⟩

/-- A typed store whose terms have consistent operators and `ExprAnnTyped` annotations is well
    formed for evaluation, with the declared types as its type map. -/
private def stepWFOf {F : Lambda.Factory CoreLParams} {σ : RStore Expression}
    {T : Std.TreeMap CoreIdent LMonoTy identCmp} (hσ : StoreT T σ)
    (hops : ∀ x u, σ x = some u → OpsConsistent F u)
    (hann : ∀ x u, σ x = some u → ExprAnnTyped T u) :
    Lambda.Env.StepWF F σ where
  typed :=
    { tyMap := T.toList
      wt := fun x e ty hx hty => by
        obtain ⟨τ, hτ, ht⟩ := hσ x e hx
        rw [find?_toList, hτ] at hty
        cases hty
        exact ht
      cover := fun x e hx => by
        obtain ⟨τ, hτ, -⟩ := hσ x e hx
        exact ⟨τ, by rw [find?_toList, hτ]⟩ }
  lc := fun x e hx => HasTypeA_nil_lcAt (hσ x e hx).choose_spec.2
  ops := hops
  annot := fun x e hx => annotated_of_annT (hann x e hx)

/-- A term mentioning only symbol names is `ExprAnnTyped` when it is typed and no declared type is a
    symbol's. -/
private theorem annT_of_syms {pre : String} {T : Std.TreeMap CoreIdent LMonoTy identCmp}
    (hT : ∀ x τ, T[x]? = some τ → isSymName pre x = false) {n : NameSet} (hk : KnownFunctional n)
    {u : Expression.Expr} (hu : VarsIn pre n u) : ExprAnnTyped T u := fun y τ? hy => by
  obtain ⟨hn, hs⟩ := hu _ hy
  obtain ⟨τy, h1, -⟩ := hk.2 _ hn
  refine ⟨τy, h1, fun τ' hτ' => ?_⟩
  rw [hT y τ' hτ'] at hs; cases hs

/-- Binding a variable to a term of its declared type keeps a store typed. -/
private theorem storeT_update {T : Std.TreeMap CoreIdent LMonoTy identCmp}
    {σ : RStore Expression} {x : CoreIdent} {v : Expression.Expr} (hσ : StoreT T σ)
    (hv : ∀ τ, T[x]? = some τ → LExpr.HasTypeA [] v τ) (hx : ∃ τ, T[x]? = some τ) :
    StoreT T (RStore.update σ x v) := by
  intro y t hy
  unfold RStore.update at hy
  split at hy
  · rename_i hyx
    subst hyx
    cases hy
    obtain ⟨τ, hτ⟩ := hx
    exact ⟨τ, hτ, hv τ hτ⟩
  · exact hσ y t hy

/-- The type a typed term is drawn at by `x := *` is its own. -/
private theorem typeOf_typed {F : Lambda.Factory CoreLParams} {u : Expression.Expr} {τ : LMonoTy}
    (hu : LExpr.HasTypeA [] u τ) {ty : Expression.Ty}
    (h : InterpLang.typeOf (P := Expression) F u = some ty) : ty.toMonoType? = some τ := by
  simp only [InterpLang.typeOf, Option.map_eq_some_iff] at h
  obtain ⟨τ', hτ, rfl⟩ := h
  have h1 : u.typeCheck [] = some τ' := by
    unfold LExpr.typeCheckWith at hτ
    split at hτ <;> simp_all
  rw [LExpr.HasTypeA_to_typeCheck hu] at h1
  cases h1
  rfl

/-- What a base command needs of its expressions to keep the store typed: the right-hand side
    of a deterministic `init` or `set` has the declared type of its variable, with `ExprAnnTyped`
    annotations, and the variable an `init` declares has its declared type. -/
@[expose] def CmdStoreTyped (T : Std.TreeMap CoreIdent LMonoTy identCmp) :
    Imperative.Cmd Expression → Prop
  | .init x ty (.det e) _ => ∃ τ, ty.toMonoType? = some τ ∧ T[x]? = some τ ∧
      LExpr.HasTypeA [] e τ ∧ ExprAnnTyped T e
  | .init x ty .nondet _ => ∀ τ, ty.toMonoType? = some τ → T[x]? = some τ
  | .set x (.det e) _ => ∃ τ, T[x]? = some τ ∧ LExpr.HasTypeA [] e τ ∧ ExprAnnTyped T e
  | _ => True

/-- What an `assume` or an `assert` (which assumes its condition after checking it) needs of its
    condition to keep the path condition typed: it is Boolean, with `ExprAnnTyped` annotations.
    Other commands impose nothing. -/
@[expose] def CmdCondTyped (T : Std.TreeMap CoreIdent LMonoTy identCmp) :
    Imperative.Cmd Expression → Prop
  | .assume _ e _ | .assert _ e _ => LExpr.HasTypeA [] e .bool ∧ ExprAnnTyped T e
  | _ => True

/-- An `init` declares its variable at a monotype that is its declared type in `T`. -/
private def InitT (T : Std.TreeMap CoreIdent LMonoTy identCmp) :
    Imperative.Cmd Expression → Prop
  | .init x ty _ _ => ∃ τ, ty.toMonoType? = some τ ∧ T[x]? = some τ
  | _ => True

/-- The variable an `init` declares. -/
private def initVar? : Imperative.Cmd Expression → Option CoreIdent
  | .init x _ _ _ => some x
  | _ => none

section Typed

variable {c : ExploreCfg} {T : Std.TreeMap CoreIdent LMonoTy identCmp}
  {F : Lambda.Factory CoreLParams}

/-- Evaluating a typed term with `ExprAnnTyped` annotations over a store typed by `T`, in an
    environment that meets `EnvIn`, gives a term of the same type. -/
private theorem symEval_typed {n : NameSet} {env : @IEnv Expression (symLang c)}
    (hE : EnvIn c F n env) (hTK : ∀ x τ, T[x]? = some τ → isSymName c.pre x = false)
    (hσT : StoreT T (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)))
    {e v : Expression.Expr} {τ : LMonoTy} (he : exprOKA c.pre F e = true)
    (h1 : LExpr.HasTypeA [] e τ) (hA : ExprAnnTyped T e)
    (hv : symEval c (@IEnv.factory _ (symLang c) env)
      (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)) e = some v) :
    LExpr.HasTypeA [] v τ := by
  letI := symLang c
  obtain ⟨hin, hF, hk, hfac, hvals⟩ := hE
  rw [hfac] at hv
  exact (symEval_wf hF.sound (stepWFOf hσT (fun x u hu => (hvals x u hu).2)
    (fun x u hu => annT_of_syms hTK hk (hin x u hu).2)) h1 (exprOKA_vals he).2
    (annotated_of_annT hA) hv).1

/-- One base command keeps the store typed: from a store typed at every variable but the one
    an `init` declares, in an environment that meets `EnvIn`. -/
private theorem ft_stepBaseCmdStore {n : NameSet} (fuel : Nat) (env : @IEnv Expression (symLang c))
    (base : Imperative.Cmd Expression) (hE : EnvIn c F n env)
    (hσ : ∀ y t, (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)) y =
      some t → initVar? base ≠ some y → ∃ τ, T[y]? = some τ ∧ LExpr.HasTypeA [] t τ)
    (hTK : ∀ x τ, T[x]? = some τ → isSymName c.pre x = false) (hcmd : CmdStoreTyped T base)
    (hcond : CmdCondTyped T base) (hb : cmdOKA c.pre F (.cmd base) = true) :
    letI := symLang c
    letI := forkEffects c (havocName base)
    Ft c T (stepBaseCmdStore (m := ForkM) fuel env.factory env.store base)
      (fun σ' => StoreT T (@IStore.get Expression (symLang c) _ σ') ∧ InitT T base) := by
  letI := symLang c
  letI := forkEffects c (havocName base)
  obtain ⟨hin, hF, hk, hfac, hvals⟩ := hE
  have heval : ∀ (hσT : StoreT T env.store.get) {e v : Expression.Expr} {τ : LMonoTy},
      exprOKA c.pre F e = true → LExpr.HasTypeA [] e τ → ExprAnnTyped T e →
      symEval c env.factory env.store.get e = some v → LExpr.HasTypeA [] v τ :=
    fun hσT {e v τ} he h1 hA hv => by
      rw [hfac] at hv
      exact (symEval_wf hF.sound (stepWFOf hσT (fun x u hu => (hvals x u hu).2)
        (fun x u hu => annT_of_syms hTK hk (hin x u hu).2)) h1 (exprOKA_vals he).2
        (annotated_of_annT hA) hv).1
  unfold stepBaseCmdStore
  cases base with
  | init name ty e md =>
    simp only [cmdOKA, Bool.and_eq_true, Bool.not_eq_true'] at hb
    have hσT : (env.store.get name).isSome = false → StoreT T env.store.get := fun hnone y t hy =>
      hσ y t hy fun h => by
        simp only [initVar?, Option.some.injEq] at h
        subst h
        rw [hy] at hnone; cases hnone
    cases e with
    | det e =>
      obtain ⟨τ, hτ, hTx, h1, hA⟩ := hcmd
      simp only [guardOKA] at hb
      dsimp only [InterpMeter.evalE_unmetered]
      split
      · exact Triple.throw _
      · rename_i hnb
        split
        · exact Triple.throw _
        · rename_i v hv
          split
          · have hσ0 := hσT (by simpa using hnb)
            refine Triple.pure _ fun _ _ => ⟨?_, τ, hτ, hTx⟩
            rw [IStore.get_update]
            exact storeT_update hσ0 (fun τ' h => by
              rw [hTx] at h; cases h; exact heval hσ0 hb.1.2 h1 hA hv) ⟨τ, hTx⟩
          · exact Triple.throw _
    | nondet =>
      dsimp only
      split
      · exact Triple.throw _
      · rename_i hnb
        refine Triple.bindV (ft_choose _ _ _ _) fun v ⟨τ, hτ, hvt⟩ => Triple.pure _ fun _ _ => ⟨?_,
            τ, hτ, hcmd τ hτ⟩
        rw [IStore.get_update]
        exact storeT_update (hσT (by simpa using hnb)) (fun τ' h => by
          rw [hcmd τ hτ] at h; cases h; exact hvt) ⟨τ, hcmd τ hτ⟩
  | set name e md =>
    have hσT : StoreT T env.store.get := fun y t hy => hσ y t hy (by simp [initVar?])
    simp only [cmdOKA] at hb
    cases e with
    | det e =>
      obtain ⟨τ, hTx, h1, hA⟩ := hcmd
      simp only [guardOKA] at hb
      dsimp only [InterpMeter.evalE_unmetered]
      split
      · exact Triple.throw _
      · split
        · exact Triple.throw _
        · rename_i v hv
          split
          · refine Triple.pure _ fun _ _ => ⟨?_, trivial⟩
            rw [IStore.get_update]
            exact storeT_update hσT (fun τ' h => by
              rw [hTx] at h; cases h; exact heval hσT hb h1 hA hv) ⟨τ, hTx⟩
          · exact Triple.throw _
    | nondet =>
      dsimp only
      split
      · exact Triple.throw _
      · rename_i old hold
        obtain ⟨τx, hTx, hold'⟩ := hσT name old hold
        split
        · exact Triple.throw _
        · rename_i ty hty
          have hm := typeOf_typed hold' hty
          refine Triple.bindV (ft_choose _ _ _ _) fun v ⟨τv, hτv, hvt⟩ => ?_
          rw [hm] at hτv
          cases hτv
          split
          · refine Triple.pure _ fun _ _ => ⟨?_, trivial⟩
            rw [IStore.get_update]
            exact storeT_update hσT (fun τ' h => by
              rw [hTx] at h; cases h; exact hvt) ⟨τx, hTx⟩
          · exact Triple.throw _
  | check l e md | cover l e md =>
    have hσT : StoreT T env.store.get := fun y t hy => hσ y t hy (by simp [initVar?])
    dsimp only
    exact Triple.bindV
        (Triple.forM _ _ fun ev hev => ft_emit _ ev fun arg harg => by
          simp only [Cmd.rEmittedEvents, List.mem_singleton] at hev
          subst hev; cases harg) fun _ _ => Triple.pure _ fun _ _ => ⟨hσT, trivial⟩
  | assert l e md =>
    have hσT : StoreT T env.store.get := fun y t hy => hσ y t hy (by simp [initVar?])
    simp only [cmdOKA] at hb
    dsimp only
    exact Triple.bindV
        (Triple.forM _ _ fun ev hev => ft_emit _ ev fun arg harg v hv => by
          simp only [Cmd.rEmittedEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl
          · cases harg
          · cases harg
            exact heval hσT hb hcond.1 hcond.2 hv) fun _ _ => Triple.pure _ fun _ _ =>
        ⟨hσT, trivial⟩
  | assume l e md =>
    have hσT : StoreT T env.store.get := fun y t hy => hσ y t hy (by simp [initVar?])
    simp only [cmdOKA] at hb
    dsimp only
    exact Triple.bindV
        (Triple.forM _ _ fun ev hev => ft_emit _ ev fun arg harg v hv => by
          simp only [Cmd.rEmittedEvents, List.mem_singleton] at hev
          subst hev
          cases harg
          exact heval hσT hb hcond.1 hcond.2 hv) fun _ _ => Triple.pure _ fun _ _ =>
        ⟨hσT, trivial⟩

/-- One base command, then the naming of a deterministically assigned value, keeps the store
    typed. -/
private theorem ft_stepBase {n : NameSet} (fuel : Nat) (env : @IEnv Expression (symLang c))
    (base : Imperative.Cmd Expression) (hE : EnvIn c F n env)
    (hσ : ∀ y t, (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)) y =
      some t → initVar? base ≠ some y → ∃ τ, T[y]? = some τ ∧ LExpr.HasTypeA [] t τ)
    (hTK : ∀ x τ, T[x]? = some τ → isSymName c.pre x = false) (hcmd : CmdStoreTyped T base)
    (hcond : CmdCondTyped T base) (hb : cmdOKA c.pre F (.cmd base) = true) :
    Ft c T (stepBase c fuel env base)
      (fun σ' => StoreT T (@IStore.get Expression (symLang c) _ σ') ∧ InitT T base) := by
  letI := symLang c
  unfold stepBase
  refine Triple.bindV (ft_stepBaseCmdStore fuel env base hE hσ hTK hcmd hcond hb)
    fun σ' ⟨hσ', hI⟩ => ?_
  dsimp only
  split
  · rename_i x _
    split
    · rename_i v hv
      obtain ⟨τ, hτ, hvt⟩ := hσ' x v hv
      refine Triple.bindV (ft_nameValue x v fun τ' h => by rw [hτ] at h; cases h; exact hvt)
        fun t ht => Triple.pure _ fun _ _ => ⟨?_, hI⟩
      rw [IStore.get_update]
      exact storeT_update hσ' ht ⟨τ, hτ⟩
    · exact Triple.pure _ fun _ _ => ⟨hσ', hI⟩
  · exact Triple.pure _ fun _ _ => ⟨hσ', hI⟩

/-- A command step ends at a terminal configuration whose store is typed. -/
private theorem ft_symStepCmd {n : NameSet} (fuel : Nat) (env : @IEnv Expression (symLang c))
    (cmd : Command) (hE : EnvIn c F n env)
    (hσ : ∀ y t, (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)) y =
      some t → (∀ base, cmd = .cmd base → initVar? base ≠ some y) →
      ∃ τ, T[y]? = some τ ∧ LExpr.HasTypeA [] t τ)
    (hTK : ∀ x τ, T[x]? = some τ → isSymName c.pre x = false)
    (hcmd : ∀ base, cmd = .cmd base → CmdStoreTyped T base)
    (hcond : ∀ base, cmd = .cmd base → CmdCondTyped T base) (hb : cmdOKA c.pre F cmd = true) :
    Ft c T (symStepCmd c fuel env cmd)
      (fun k => ∃ σ', k = @IConfig.terminal Expression (symLang c) Command
          (@IEnv.mk _ (symLang c) σ' (@IEnv.factory _ (symLang c) env)) ∧
        StoreT T (@IStore.get Expression (symLang c) _ σ') ∧
        ∀ base, cmd = .cmd base → InitT T base) := by
  letI := symLang c
  cases cmd with
  | call _ _ _ => exact Triple.throw _
  | cmd base =>
    show Ft c T (stepBase c fuel env base >>= fun store => pure _) _
    exact Triple.bindV (ft_stepBase fuel env base hE (fun y t hy h => hσ y t hy fun _ he => by
        cases he; exact h) hTK (hcmd base rfl) (hcond base rfl) hb)
      fun σ' ⟨hσ', hI⟩ => Triple.pure _ fun _ _ => ⟨σ', rfl, hσ', fun _ he => by cases he; exact hI⟩

end Typed

/-! ## Typed configurations -/

/-- `Γ` gives each variable it types a monotype that is the variable's declared type in `T`. -/
@[expose] def TypingCompat (T : Std.TreeMap CoreIdent LMonoTy identCmp) (Γ : VarTyping Expression) :
    Prop :=
  ∀ x ty, Γ x = some ty → ∃ τ, ty.toMonoType? = some τ ∧ T[x]? = some τ

/-- `Γ'` types every variable `Γ` types, at the same type. -/
@[expose] def TypingSub (Γ Γ' : VarTyping Expression) : Prop :=
  ∀ x ty, Γ x = some ty → Γ' x = some ty

/-- The statements `ss` are typed under `Γ`: their right-hand sides have the types of their
    variables, their annotations agree with `Γ` and their declarations, they redeclare none of
    the names `D` in scope, `D` holds every name `Γ` types, and their conditions are Boolean. -/
@[expose] def StmtsTyped (Γ : VarTyping Expression) (D : List Expression.Ident)
    (ss : List Statement) : Prop :=
  Block.rhsTyped Expression.Typed Γ ss ∧ Block.fvarTypesWellAnnotated Γ ss ∧
    PassiveVC.Block.NoShadow D ss ∧ (∀ x ty, Γ x = some ty → x ∈ D) ∧
    Block.condsTyped Expression.Typed ss

/-- A typing extended by no declarations is itself. -/
private theorem extend_nil (Γ : VarTyping Expression) : Γ.extend [] = Γ := by
  funext y; rfl

/-- Looking up `y` in `Γ` extended by the declaration `(x, ty)` gives `ty` when `x = y`, and
    `Γ y` otherwise. -/
private theorem extend_single (Γ : VarTyping Expression) (x : Expression.Ident)
    (ty : Expression.Ty) (y : Expression.Ident) :
    Γ.extend [(x, ty)] y = if x = y then some ty else Γ y := by
  simp only [VarTyping.extend, List.find?_cons, List.find?_nil]
  by_cases h : x = y
  · subst h; simp
  · have : (x == y) = false := beq_eq_false_iff_ne.2 h
    simp [this, h]

/-- No declared type is a symbol's. -/
@[expose] def TKeys (pre : String) (T : Std.TreeMap CoreIdent LMonoTy identCmp) : Prop :=
  ∀ x τ, T[x]? = some τ → isSymName pre x = false

/-- `Γ` typed at the type `T` gives `x`, with `x` added, stays compatible. -/
private theorem compat_insert {T : Std.TreeMap CoreIdent LMonoTy identCmp}
    {Γ : VarTyping Expression} (hc : TypingCompat T Γ) {x : CoreIdent} (hx : Γ x = none)
        (τ : LMonoTy) :
    TypingCompat (T.insert x τ) Γ := by
  intro y ty hy
  obtain ⟨τ', h1, h2⟩ := hc y ty hy
  refine ⟨τ', h1, ?_⟩
  have hxy : x ≠ y := fun h => by subst h; rw [hx] at hy; cases hy
  rw [Std.TreeMap.getElem?_insert, ite_eq_right (mt Std.LawfulEqCmp.eq_of_compare hxy)]
  exact h2

/-- An expression annotated at `Γ`'s types, under a `Γ` compatible with `T`, is `ExprAnnTyped`. -/
private theorem annT_of_annotates {T : Std.TreeMap CoreIdent LMonoTy identCmp}
    {Γ : VarTyping Expression} (hc : TypingCompat T Γ) {e : Expression.Expr}
    (ha : Γ.annotates (HasFvars.getTypedFvars (P := Expression) e))
    (hann : ∀ y τ?, (y, τ?) ∈ e.freeVars → ∃ τy, τ? = some τy) : ExprAnnTyped T e := by
  intro y τ? hy
  obtain ⟨τy, rfl⟩ := hann y τ? hy
  refine ⟨τy, rfl, fun τ' hτ' => ?_⟩
  have hm : (y, (.forAll [] τy : Expression.Ty)) ∈ HasFvars.getTypedFvars (P := Expression) e :=
    List.mem_filterMap.2 ⟨(y, some τy), hy, rfl⟩
  obtain ⟨τ, hτ, hT⟩ := hc _ _ (ha _ _ hm)
  cases hτ
  rw [hT] at hτ'
  exact Option.some.inj hτ'

/-- The declared types `T0` with the variable the command declares, if any, at its type. -/
private def cmdTypes (T0 : Std.TreeMap CoreIdent LMonoTy identCmp) :
    Command → Std.TreeMap CoreIdent LMonoTy identCmp
  | .cmd (.init x ty _ _) => match ty.toMonoType? with
    | some τ => T0.insert x τ
    | none => T0
  | _ => T0

/-- A typing under a larger one keeps compatibility. -/
private theorem compat_mono {T : Std.TreeMap CoreIdent LMonoTy identCmp}
    {Γ Γ' : VarTyping Expression} (h : TypingSub Γ Γ') (hc : TypingCompat T Γ') :
    TypingCompat T Γ :=
  fun x ty hx => hc x ty (h x ty hx)

/-- A type an extended typing gives is a declaration's or the typing's. -/
private theorem extend_cases {Γ : VarTyping Expression}
    {Dx : List (Expression.Ident × Expression.Ty)} {y : Expression.Ident} {ty : Expression.Ty}
    (h : Γ.extend Dx y = some ty) : (∃ p ∈ Dx, p.1 = y) ∨ Γ y = some ty := by
  simp only [VarTyping.extend] at h
  split at h
  · rename_i d hd
    exact Or.inl ⟨d, List.mem_of_find?_eq_some hd, by
      have := List.find?_some hd; simpa using this⟩
  · exact Or.inr h

/-- Extending by the same declarations keeps a typing under a larger one. -/
private theorem extend_mono {Γ Γ' : VarTyping Expression}
    {Dx : List (Expression.Ident × Expression.Ty)} (h : TypingSub Γ Γ') :
    TypingSub (Γ.extend Dx) (Γ'.extend Dx) := by
  intro y ty hy
  simp only [VarTyping.extend] at hy ⊢
  split at hy
  · exact hy
  · exact h _ _ hy

/-- Declarations of names a typing does not type extend it. -/
private theorem extend_sub {Γ : VarTyping Expression}
    {Dx : List (Expression.Ident × Expression.Ty)} (h : ∀ p ∈ Dx, Γ p.1 = none) :
    TypingSub Γ (Γ.extend Dx) := by
  intro y ty hy
  simp only [VarTyping.extend]
  split
  · rename_i d hd
    have hdy : d.1 = y := by have := List.find?_some hd; simpa using this
    rw [← hdy, h d (List.mem_of_find?_eq_some hd)] at hy
    cases hy
  · exact hy

section Typed

variable {c : ExploreCfg} {F : Lambda.Factory CoreLParams}

/-- **A typed command step.** A command typed under `Γ`, which `T0` is compatible with, from a
    store typed by `T0`, ends at a terminal configuration whose store is typed by the types
    after its declaration (`cmdTypes`), under which `Γ`, and `Γ` with the declaration added, stay
    compatible. -/
private theorem ft_cmdLeaf {n : NameSet} {T0 : Std.TreeMap CoreIdent LMonoTy identCmp} (fuel : Nat)
    (env : @IEnv Expression (symLang c)) (cmd : Command) {Γ : VarTyping Expression}
    {D : List Expression.Ident} (hc : TypingCompat T0 Γ) (hl : StmtsTyped Γ D [.cmd cmd])
    (hσ : StoreT T0 (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)))
    (hE : EnvIn c F n env) (hTK : TKeys c.pre T0) (hb : cmdOKA c.pre F cmd = true) :
    Ft c (cmdTypes T0 cmd)
      (symStepCmd c fuel env cmd)
      (fun k => ∃ σ', k = @IConfig.terminal Expression (symLang c) Command
          (@IEnv.mk _ (symLang c) σ' (@IEnv.factory _ (symLang c) env)) ∧
        StoreT (cmdTypes T0 cmd)
          (@IStore.get Expression (symLang c) _ σ') ∧
        TypingCompat (cmdTypes T0 cmd) Γ ∧
        TypingCompat (cmdTypes T0 cmd)
          (Γ.extend (Stmt.typedDefinedVars (.cmd cmd)))) := by
  letI := symLang c
  obtain ⟨hrhs, hfv, hns, hD, hcd⟩ := hl
  simp only [Block.rhsTyped, Stmt.rhsTyped, Block.fvarTypesWellAnnotated,
    Stmt.fvarTypesWellAnnotated, PassiveVC.Block.NoShadow, PassiveVC.Stmt.NoShadow,
    and_true] at hrhs hfv hns
  generalize hT : cmdTypes T0 cmd = T
  -- `Γ` stays compatible, and every variable but the declared one keeps its type.
  have hkeep : ∀ y, (∀ base, cmd = .cmd base → initVar? base ≠ some y) → T[y]? = T0[y]? := by
    intro y hy
    subst hT
    unfold cmdTypes
    cases cmd with
    | cmd base =>
      cases base with
      | init x ty e md =>
        dsimp only
        split
        · have hxy : x ≠ y := fun h => hy _ rfl (by simp [initVar?, h])
          rw [Std.TreeMap.getElem?_insert, ite_eq_right (mt Std.LawfulEqCmp.eq_of_compare hxy)]
        · rfl
      | _ => rfl
    | call => rfl
  have hcT : TypingCompat T Γ := by
    subst hT
    unfold cmdTypes
    cases cmd with
    | cmd base =>
      cases base with
      | init x ty e md =>
        dsimp only
        split
        · refine compat_insert hc ?_ _
          cases hΓ : Γ x with
          | none => rfl
          | some ty' => exact absurd (hD x ty' hΓ) (hns x (by simp [Command.definedVars,
              CmdExt.definedVars, Cmd.definedVars]))
        · exact hc
      | _ => exact hc
    | call => exact hc
  have hTK' : TKeys c.pre T := by
    intro y τ hy
    by_cases hy' : ∀ base, cmd = .cmd base → initVar? base ≠ some y
    · rw [hkeep y hy'] at hy; exact hTK y τ hy
    · simp only [Classical.not_forall] at hy'
      obtain ⟨base, rfl, hb'⟩ := hy'
      cases base with
      | init x ty e md =>
        simp only [initVar?, ne_eq, Option.some.injEq, Decidable.not_not] at hb'
        subst hb'
        simp only [cmdOKA, Bool.and_eq_true, Bool.not_eq_true'] at hb
        exact hb.1.1
      | _ => simp [initVar?] at hb'
  have hσ' : ∀ y t, (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)) y =
      some t → (∀ base, cmd = .cmd base → initVar? base ≠ some y) →
      ∃ τ, T[y]? = some τ ∧ LExpr.HasTypeA [] t τ := fun y t hy hne => by
    rw [hkeep y hne]; exact hσ y t hy
  -- The command's typing facts at `T`.
  have hcmd : ∀ base, cmd = .cmd base → CmdStoreTyped T base := by
    intro base hbase
    subst hbase
    cases base with
    | init x ty e md =>
      cases e with
      | det e =>
        obtain ⟨τ, hτ, -, hann, h1⟩ := hrhs
        refine ⟨τ, hτ, ?_, h1, annT_of_annotates hcT hfv fun y τ? hy => ?_⟩
        · subst hT; simp only [cmdTypes, hτ, Std.TreeMap.getElem?_insert_self]
        · obtain ⟨τy, h, -⟩ := hann y τ? hy; exact ⟨τy, h⟩
      | nondet =>
        intro τ hτ
        subst hT; simp only [cmdTypes, hτ, Std.TreeMap.getElem?_insert_self]
    | set x e md =>
      cases e with
      | det e =>
        obtain ⟨ty, hΓx, τ, hτ, -, hann, h1⟩ := hrhs x (by simp)
        obtain ⟨τ', hτ', hTx⟩ := hcT x ty hΓx
        rw [hτ] at hτ'; cases hτ'
        exact ⟨τ, hTx, h1, annT_of_annotates hcT hfv fun y τ? hy => by
          obtain ⟨τy, h, -⟩ := hann y τ? hy; exact ⟨τy, h⟩⟩
      | nondet => trivial
    | _ => trivial
  -- An `assume`'s or an `assert`'s condition is Boolean at `T`.
  have hcond : ∀ base, cmd = .cmd base → CmdCondTyped T base := by
    intro base hbase
    subst hbase
    cases base with
    | assume l e md | assert l e md =>
      simp only [Block.condsTyped, Stmt.condsTyped, CmdExt.condsTyped, and_true] at hcd
      obtain ⟨τ, hτ, -, hann, h1⟩ := hcd
      have hτb : τ = .bool := by
        have h0 : (HasBool.boolTy : Expression.Ty).toMonoType? = some .bool := rfl
        exact (Option.some.inj (h0.symm.trans hτ)).symm
      subst hτb
      exact ⟨h1, annT_of_annotates hcT hfv fun y τ? hy => by
        obtain ⟨τy, h, -⟩ := hann y τ? hy; exact ⟨τy, h⟩⟩
    | _ => trivial
  refine (ft_symStepCmd fuel env cmd hE hσ' hTK' hcmd hcond hb).post fun k _ ⟨σ', hk, hst, hI⟩ =>
    ⟨σ', hk, hst, hcT, ?_⟩
  cases cmd with
  | cmd base =>
    cases base with
    | init x ty e md =>
      obtain ⟨τ, hτ, hTx⟩ := hI _ rfl
      intro y ty' hy
      have hd : Stmt.typedDefinedVars (P := Expression) (C := Command)
          (.cmd (.cmd (.init x ty e md))) = [(x, ty)] := rfl
      rw [hd, extend_single] at hy
      split at hy
      · rename_i hxy
        subst hxy
        cases hy
        exact ⟨τ, hτ, hTx⟩
      · exact hcT y ty' hy
    | _ => exact (extend_nil Γ).symm ▸ hcT
  | call => exact (extend_nil Γ).symm ▸ hcT

/-- Resolving a guard whose deterministic condition evaluates to a Boolean term keeps the
    declared types and `PathT`. -/
private theorem ft_resolveGuard {T : Std.TreeMap CoreIdent LMonoTy identCmp} (fuel : Nat)
    (env : @IEnv Expression (symLang c)) (g : ExprOrNondet Expression)
    (hg : ∀ e, g = .det e → ∀ v, symEval c (@IEnv.factory _ (symLang c) env)
      (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)) e = some v →
      LExpr.HasTypeA [] v .bool) :
    Ft c T (@resolveGuard Expression ForkM _ _ (symLang c) _ (forkEffects c) _ _ fuel env g)
      (fun _ => True) := by
  cases g with
  | det e =>
    unfold resolveGuard
    dsimp only [InterpMeter.evalE_unmetered]
    split
    · rename_i v hv
      split
      · exact Triple.pure _ fun _ _ => trivial
      · exact Triple.pure _ fun _ _ => trivial
      · exact ft_branch _ _ _ (hg e rfl v hv)
    · exact Triple.throw _
  | nondet =>
    unfold resolveGuard
    dsimp only
    refine Triple.bindV (ft_choose _ _ _ _) fun v _ => ?_
    split
    · exact Triple.pure _ fun _ _ => trivial
    · exact Triple.pure _ fun _ _ => trivial
    · exact Triple.throw _

end Typed

/-! ## The declared types a procedure's run starts with -/

/-- Inserting a formal and its `old` name at its type. -/
private abbrev insFormal (t : Std.TreeMap CoreIdent LMonoTy identCmp)
    (xt : CoreIdent × LMonoTy) : Std.TreeMap CoreIdent LMonoTy identCmp :=
  (t.insert xt.1 xt.2).insert (CoreIdent.mkOld xt.1.name) xt.2

/-- Inserting formals and their `old` names other than `y` keeps the type at `y`. -/
private theorem foldl_insFormal_keep (y : CoreIdent) :
    ∀ (l : List (CoreIdent × LMonoTy)) (tm : Std.TreeMap CoreIdent LMonoTy identCmp),
      (∀ xt ∈ l, xt.1 ≠ y ∧ CoreIdent.mkOld xt.1.name ≠ y) →
      (l.foldl insFormal tm)[y]? = tm[y]?
  | [], _, _ => rfl
  | xt :: l, tm, h => by
    simp only [List.foldl_cons]
    rw [foldl_insFormal_keep y l _ fun x hx => h x (List.mem_cons_of_mem _ hx)]
    obtain ⟨h1, h2⟩ := h xt List.mem_cons_self
    simp only [insFormal]
    rw [Std.TreeMap.getElem?_insert, ite_eq_right (mt Std.LawfulEqCmp.eq_of_compare h2),
      Std.TreeMap.getElem?_insert, ite_eq_right (mt Std.LawfulEqCmp.eq_of_compare h1)]

/-- With distinct formal names, none of them an `old` name of a formal, the declared types give
    each formal and its `old` name the formal's type. -/
private theorem foldl_insFormal_lookup :
    ∀ (l : List (CoreIdent × LMonoTy)) (tm : Std.TreeMap CoreIdent LMonoTy identCmp),
      (l.map (·.1)).Nodup → (∀ x ∈ l, ∀ y ∈ l, CoreIdent.mkOld x.1.name ≠ y.1) →
      ∀ xt ∈ l, (l.foldl insFormal tm)[xt.1]? = some xt.2 ∧
        (l.foldl insFormal tm)[CoreIdent.mkOld xt.1.name]? = some xt.2
  | [], _, _, _, _, h => by cases h
  | x0 :: l, tm, hnd, hold, xt, hxt => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hxt with rfl | hxt
    · have hne : ∀ y ∈ l, y.1 ≠ xt.1 := fun y hy h => hnd.1 (h ▸ List.mem_map_of_mem hy)
      refine ⟨?_, ?_⟩
      · rw [foldl_insFormal_keep _ l _ fun y hy =>
          ⟨hne y hy, hold y (List.mem_cons_of_mem _ hy) xt List.mem_cons_self⟩]
        simp only [insFormal]
        rw [Std.TreeMap.getElem?_insert, ite_eq_right (mt Std.LawfulEqCmp.eq_of_compare
          (CoreIdent.ne_mkOld xt.1).symm), Std.TreeMap.getElem?_insert_self]
      · rw [foldl_insFormal_keep _ l _ fun y hy =>
          ⟨(hold xt List.mem_cons_self y (List.mem_cons_of_mem _ hy)).symm, fun h =>
            hne y hy (coreIdent_eq_of_name (CoreIdent.mkOld_injective h))⟩]
        simp only [insFormal, Std.TreeMap.getElem?_insert_self]
    · exact foldl_insFormal_lookup l _ hnd.2
        (fun a ha b hb => hold a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) xt hxt

/-- The declared types of a well-formed procedure give each formal and its `old` name the
    formal's type. -/
private theorem procTypes_getElem?_of_formal {q : Procedure} (hwf : ProcFormalsOK q) :
    ∀ xt ∈ procFormals q, (procTypes q)[xt.1]? = some xt.2 ∧
      (procTypes q)[CoreIdent.mkOld xt.1.name]? = some xt.2 := by
  have hnd := hwf.formalsNodup
  have hold := hwf.formalsNotOld
  have := foldl_insFormal_lookup (procFormals q) {} hnd
    (fun x _ y hy h => hold y hy x.1.name h.symm)
  exact this

/-- The store a run of a well-formed procedure starts from is typed by its declared types. -/
private theorem procStartStore_typed {q : Procedure}
    (hwf : ProcFormalsOK q) (c : ExploreCfg) :
    StoreT (procTypes q) (@IStore.get _ (symLang c) _ (procStartStore c q).1) := by
  letI := symLang c
  have hlk := procTypes_getElem?_of_formal hwf
  intro y v hy
  obtain ⟨xt, hxt, hyx, hty⟩ := procStartStore_inv c q (fun y v =>
      ∃ xt ∈ procFormals q, (y = xt.1 ∨ y = CoreIdent.mkOld xt.1.name) ∧ LExpr.HasTypeA [] v xt.2)
    (fun _ xt hk => ⟨xt, List.mem_of_getElem? hk, .inl rfl, by
      rw [mkSym_eq]
      exact .read (by intro c hc; simp [Lambda.LocShape.children_identifier] at hc)⟩)
    (fun g hg _ v ⟨xt, hxt, hx, hty⟩ => by
      rcases hx with rfl | hx
      · exact ⟨xt, hxt, .inr rfl, hty⟩
      · exfalso
        obtain ⟨xi, hxi, rfl⟩ : ∃ xi ∈ procFormals q, xi.1 = g := by
          rw [ListMap.keys_eq_map_fst] at hg
          obtain ⟨xi, hxi, rfl⟩ := List.mem_map.1 hg
          exact ⟨xi, List.mem_append_left _ hxi, rfl⟩
        exact hwf.formalsNotOld xi hxi _ hx) hy
  rcases hyx with rfl | rfl
  · exact ⟨xt.2, (hlk xt hxt).1, hty⟩
  · exact ⟨xt.2, (hlk xt hxt).2, hty⟩

/-- **No formal of a procedure, nor a formal's `old` name, is a symbol's name** in a run of the
    procedure (`TKeys` of `procTypes`, for the run's symbol prefix), when none of the
    procedure's names could be the run's symbols' (`ProcNamesFree`). -/
private theorem tKeys_procTypes (cfg : ExploreCfg) (p : Procedure) (extraNames : List String)
    (tag : String) {free : Bool} (hfree : ProcNamesFree free p) :
    TKeys (procCfg cfg p extraNames tag free).pre (procTypes p) := by
  have hkeys : ∀ (m : ListMap CoreIdent LMonoTy) (x : CoreIdent × LMonoTy), x ∈ m.toList →
      x.1 ∈ m.keys := fun m x hx => by
    rw [ListMap.keys_eq_map_fst]; exact List.mem_map_of_mem hx
  have hform : ∀ xt ∈ procFormals p, xt.1 ∈ p.header.inputs.keys ++ p.header.outputs.keys := by
    intro xt hx
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_left _ (hkeys _ _ hx)
    · exact List.mem_append_right _ (hkeys _ _ (List.mem_filter.1 hx).1)
  have hx : ∀ xt ∈ procFormals p,
      isSymName (procCfg cfg p extraNames tag free).pre xt.1 = false := fun xt h =>
    procNames_not_sym hfree (by
      unfold procNames
      simp only [List.mem_append, List.mem_map]
      exact Or.inl (Or.inl ⟨xt.1, List.mem_append.1 (hform xt h), rfl⟩))
  have hold : ∀ xt ∈ procFormals p,
      isSymName (procCfg cfg p extraNames tag free).pre (CoreIdent.mkOld xt.1.name) = false :=
    fun xt h => procNames_not_sym hfree (by
      unfold procNames
      simp only [List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨xt.1.name, ⟨xt.1, List.mem_append.1 (hform xt h), rfl⟩, rfl⟩))
  unfold procTypes
  have key : ∀ (fs : List (CoreIdent × LMonoTy)), (∀ xt ∈ fs, xt ∈ procFormals p) →
      ∀ tm : Std.TreeMap CoreIdent LMonoTy identCmp,
      TKeys (procCfg cfg p extraNames tag free).pre tm →
      TKeys (procCfg cfg p extraNames tag free).pre
        (fs.foldl (fun t (x, ty) => (t.insert x ty).insert (CoreIdent.mkOld x.name) ty) tm) := by
    intro fs
    induction fs with
    | nil => intro _ tm h; exact h
    | cons xt fs ih =>
      intro hfs tm htm
      simp only [List.foldl_cons]
      refine ih (fun y hy => hfs y (List.mem_cons_of_mem _ hy)) _ fun y τ hy => ?_
      have hxt := hfs xt List.mem_cons_self
      rw [Std.TreeMap.getElem?_insert] at hy
      split at hy
      · rename_i h
        rw [← Std.LawfulEqCmp.eq_of_compare h]; exact hold xt hxt
      · rw [Std.TreeMap.getElem?_insert] at hy
        split at hy
        · rename_i h
          rw [← Std.LawfulEqCmp.eq_of_compare h]; exact hx xt hxt
        · exact htm y τ hy
  exact key _ (fun _ h => h) _ fun _ _ h => by simp at h

end -- public section

end Core.SymExec
