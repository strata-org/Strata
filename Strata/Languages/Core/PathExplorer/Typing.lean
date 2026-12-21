/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.TreeRun
public import Strata.Transform.PassiveVCOverapproxSpec
import all Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Imperative.InterpreterConfig
import all Strata.DL.Imperative.Interpreter
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer.RefSimStructured
import all Strata.Languages.Core.PathExplorer.TreeRun
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.SymExec
import all Strata.Languages.Core.SymExecProps
import Strata.Languages.Core.PathExplorerProps
import Strata.Languages.Core.PathExplorer.Triple

/-! # The path explorer keeps its symbolic stores and definitions typed

A path of the path explorer binds each program variable to a symbolic term and records
definitions of symbols. Under a factory meeting the conditions of evaluator soundness, and for
program statements typed at the variables' declared types (`Statements.WellTyped`), every stored
term and every definition's value is well typed at the declared type of its variable or the
annotated type of its symbol (`NodesT`, `exploreProcWith_structured_nodesT`). This is what
makes every definition of the obligation procedure evaluate, so that the procedure's body runs
to its end.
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

/-- The definitions of a path state, and those of the obligations it recorded, are `DefTy`, and
    its memo is `MemoTy`. -/
private structure PathT (st : PathState) : Prop where
  defs : ∀ d ∈ st.defs, DefTy d
  segment : ∀ o ∈ st.segment, ∀ d ∈ o.defs, DefTy d
  memo : MemoTy st.memo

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
    ⟨⟨ht, hs.defs, hs.segment, hs.memo⟩, trivial, mty, hmty, by rw [mkSym_eq]; exact .read (by intro c hc; simp [Lambda.LocShape.children_identifier] at hc)⟩

/-- Emitting an event keeps the types and `PathT`. -/
private theorem ft_emit (name : String) (ev : @IEvent Expression (symLang c)) :
    Ft c T (@InterpEffects.emit Expression (symLang c) ForkM (forkEffects c name) ev)
      (fun _ => True) := by
  have hc : ∀ arg, Ft c T (evalCond arg) (fun _ => True) := fun _ =>
    Triple.evalCond _ fun _ _ _ _ _ => trivial
  have hr : ∀ k arg v, Ft c T (record k arg v) (fun _ => True) := fun _ _ _ =>
    Triple.record _ _ _ fun _ _ ⟨ht, hs⟩ o _ _ _ hd =>
      ⟨⟨ht, hs.defs, fun ob hob => by
        rcases List.mem_cons.1 hob with rfl | hob
        · exact hd ▸ hs.defs
        · exact hs.segment ob hob, hs.memo⟩, trivial, trivial⟩
  cases ev with
  | assume arg =>
    exact (hc arg).bindV fun v _ => Triple.assumeCond _ v _ (fun _ _ _ => trivial)
      fun _ _ ⟨ht, hs⟩ => ⟨⟨ht, hs.defs, hs.segment, hs.memo⟩, trivial, trivial⟩
  | assert arg => exact (hc arg).bindV fun v _ => hr _ arg v
  | cover arg => exact (hc arg).bindV fun v _ => hr _ arg v

/-- Branching on a guard keeps the types and `PathT`. -/
private theorem ft_branch (F : Lambda.Factory CoreLParams) (σ : RStore Expression)
    (g : Expression.Expr) :
    Ft c T (@InterpEffects.branch Expression (symLang c) ForkM (forkEffects c) _ F σ g)
      (fun _ => True) :=
  Triple.branch _ _ _ (fun _ _ _ _ => trivial) fun _ _ ⟨ht, hs⟩ _ _ _ _ =>
    ⟨⟨ht, hs.defs, hs.segment, hs.memo⟩, trivial, trivial⟩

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
    refine ⟨⟨rfl, fun d hd => ?_, hs.segment, hs.memo.insert (by rw [mkSym_eq]; exact .read (by intro c hc; simp [Lambda.LocShape.children_identifier] at hc))⟩,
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

/-- One base command keeps the store typed: from a store typed at every variable but the one
    an `init` declares, under the facts the known-names layer keeps (`EnvIn`). -/
private theorem ft_stepBaseCmdStore {n : NameSet} (fuel : Nat) (env : @IEnv Expression (symLang c))
    (base : Imperative.Cmd Expression) (hE : EnvIn c F n env)
    (hσ : ∀ y t, (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)) y =
      some t → initVar? base ≠ some y → ∃ τ, T[y]? = some τ ∧ LExpr.HasTypeA [] t τ)
    (hTK : ∀ x τ, T[x]? = some τ → isSymName c.pre x = false) (hcmd : CmdStoreTyped T base)
    (hb : cmdOKA c.pre F (.cmd base) = true) :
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
  | assert l e md | assume l e md | cover l e md =>
    have hσT : StoreT T env.store.get := fun y t hy => hσ y t hy (by simp [initVar?])
    dsimp only
    exact Triple.bindV
        (Triple.forM _ _ fun ev _ => ft_emit _ ev) fun _ _ => Triple.pure _ fun _ _ => ⟨hσT,
        trivial⟩

/-- One base command, then the naming of a deterministically assigned value, keeps the store
    typed. -/
private theorem ft_stepBase {n : NameSet} (fuel : Nat) (env : @IEnv Expression (symLang c))
    (base : Imperative.Cmd Expression) (hE : EnvIn c F n env)
    (hσ : ∀ y t, (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)) y =
      some t → initVar? base ≠ some y → ∃ τ, T[y]? = some τ ∧ LExpr.HasTypeA [] t τ)
    (hTK : ∀ x τ, T[x]? = some τ → isSymName c.pre x = false) (hcmd : CmdStoreTyped T base)
    (hb : cmdOKA c.pre F (.cmd base) = true) :
    Ft c T (stepBase c fuel env base)
      (fun σ' => StoreT T (@IStore.get Expression (symLang c) _ σ') ∧ InitT T base) := by
  letI := symLang c
  unfold stepBase
  refine Triple.bindV (ft_stepBaseCmdStore fuel env base hE hσ hTK hcmd hb) fun σ' ⟨hσ', hI⟩ => ?_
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
    (hcmd : ∀ base, cmd = .cmd base → CmdStoreTyped T base) (hb : cmdOKA c.pre F cmd = true) :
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
        cases he; exact h) hTK (hcmd base rfl) hb)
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
    the names `D` in scope, and `D` holds every name `Γ` types. -/
@[expose] def StmtsTyped (Γ : VarTyping Expression) (D : List Expression.Ident)
    (ss : List Statement) : Prop :=
  Block.rhsTyped Expression.Typed Γ ss ∧ Block.fvarTypesWellAnnotated Γ ss ∧
    PassiveVC.Block.NoShadow D ss ∧ ∀ x ty, Γ x = some ty → x ∈ D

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

/-- The types after the step input's declaration: the declared types `T0`, with the variable
    the configuration declares next, if any, at its type. -/
private def typesAfter (c : ExploreCfg) (T0 : Std.TreeMap CoreIdent LMonoTy identCmp)
    (k : StmtConfig c) : Std.TreeMap CoreIdent LMonoTy identCmp :=
  match (structuredShape c).declares k with
  | some (x, ty) => T0.insert x ty
  | none => T0

/-- The declared types `T0` with the variable the command declares, if any, at its type. -/
private def cmdTypes (T0 : Std.TreeMap CoreIdent LMonoTy identCmp) :
    Command → Std.TreeMap CoreIdent LMonoTy identCmp
  | .cmd (.init x ty _ _) => match ty.toMonoType? with
    | some τ => T0.insert x τ
    | none => T0
  | _ => T0

section Typed

variable {c : ExploreCfg} {F : Lambda.Factory CoreLParams}

/-- The types after a command's step input are `cmdTypes`. -/
private theorem typesAfter_cmd (T0 : Std.TreeMap CoreIdent LMonoTy identCmp)
    (env : @IEnv Expression (symLang c)) (cmd : Command) :
    typesAfter c T0 (@IConfig.stmt _ (symLang c) _ (.cmd cmd) env) = cmdTypes T0 cmd := by
  simp only [typesAfter, structuredShape, deepest]
  cases cmd with
  | cmd base =>
    cases base with
    | init x ty e md =>
      simp only [initDecl?, cmdTypes]
      cases ty.toMonoType? <;> rfl
    | _ => rfl
  | call => rfl

/-- **A typed command step.** A command typed under `Γ`, which `T0` is compatible with, from a
    store typed by `T0`, ends at a terminal configuration whose store is typed by the types
    after its declaration, under which `Γ`, and `Γ` with the declaration added, stay
    compatible. -/
private theorem ft_cmdLeaf {n : NameSet} {T0 : Std.TreeMap CoreIdent LMonoTy identCmp} (fuel : Nat)
    (env : @IEnv Expression (symLang c)) (cmd : Command) {Γ : VarTyping Expression}
    {D : List Expression.Ident} (hc : TypingCompat T0 Γ) (hl : StmtsTyped Γ D [.cmd cmd])
    (hσ : StoreT T0 (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)))
    (hE : EnvIn c F n env) (hTK : TKeys c.pre T0) (hb : cmdOKA c.pre F cmd = true) :
    Ft c (typesAfter c T0 (@IConfig.stmt _ (symLang c) _ (.cmd cmd) env))
      (symStepCmd c fuel env cmd)
      (fun k => ∃ σ', k = @IConfig.terminal Expression (symLang c) Command
          (@IEnv.mk _ (symLang c) σ' (@IEnv.factory _ (symLang c) env)) ∧
        StoreT (typesAfter c T0 (@IConfig.stmt _ (symLang c) _ (.cmd cmd) env))
          (@IStore.get Expression (symLang c) _ σ') ∧
        TypingCompat (typesAfter c T0 (@IConfig.stmt _ (symLang c) _ (.cmd cmd) env)) Γ ∧
        TypingCompat (typesAfter c T0 (@IConfig.stmt _ (symLang c) _ (.cmd cmd) env))
          (Γ.extend (Stmt.typedDefinedVars (.cmd cmd)))) := by
  letI := symLang c
  obtain ⟨hrhs, hfv, hns, hD⟩ := hl
  simp only [Block.rhsTyped, Stmt.rhsTyped, Block.fvarTypesWellAnnotated,
    Stmt.fvarTypesWellAnnotated, PassiveVC.Block.NoShadow, PassiveVC.Stmt.NoShadow,
    and_true] at hrhs hfv hns
  rw [typesAfter_cmd]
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
  refine (ft_symStepCmd fuel env cmd hE hσ' hTK' hcmd hb).post fun k _ ⟨σ', hk, hst, hI⟩ =>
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

end Typed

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

/-- The names a statement declares with their types are those it puts in scope. -/
private theorem typedDefinedVars_scope (s : Statement) :
    ∀ p ∈ Stmt.typedDefinedVars (P := Expression) (C := Command) s,
      p.1 ∈ PassiveVC.Stmt.scopeDefs s := by
  intro p hp
  cases s with
  | cmd cmd =>
    cases cmd with
    | cmd base =>
      cases base with
      | init x ty e md =>
        have hd : Stmt.typedDefinedVars (P := Expression) (C := Command)
            (.cmd (.cmd (.init x ty e md))) = [(x, ty)] := rfl
        rw [hd, List.mem_singleton] at hp
        subst hp
        simp [PassiveVC.Stmt.scopeDefs, Command.definedVars, CmdExt.definedVars,
          Cmd.definedVars]
      | _ => cases hp
    | call => cases hp
  | _ => cases hp

/-- Leaving a block keeps a store typed. -/
private theorem storeT_exit {c : ExploreCfg} {T : Std.TreeMap CoreIdent LMonoTy identCmp}
    (fr : @ScopeFrame Expression (symLang c)) (σ : @IStore Expression (symLang c))
    (h : StoreT T (@IStore.get _ (symLang c) _ σ)) :
    StoreT T (@IStore.get _ (symLang c) _ (@ScopeFrame.exit _ (symLang c) _ fr σ)) := by
  letI := symLang c
  unfold ScopeFrame.exit
  split
  · rw [IStore.get_drop]
    intro x v hv
    unfold RStore.dropVars at hv
    split at hv
    · cases hv
    · exact h x v hv
  · rw [IStore.get_ofStore]
    intro x v hv
    unfold RStore.project at hv
    split at hv
    · exact h x v hv
    · cases hv

/-- What a sequence context's statement leaves for the statements after it, declared `Dx`
    (`[]` for none): before it runs, its declarations, if it is a statement; once it has
    finished, `T` gives `Γ` with them added compatible types; in between, nothing. -/
@[expose] def SeqPending (c : ExploreCfg) (T : Std.TreeMap CoreIdent LMonoTy identCmp)
    (Γ : VarTyping Expression) (Dx : List (Expression.Ident × Expression.Ty)) :
    StmtConfig c → Prop
  | @IConfig.stmt _ (symLang c) _ s _ => Dx = [] ∨ Dx = Stmt.typedDefinedVars s
  | @IConfig.terminal _ (symLang c) _ _ => TypingCompat T (Γ.extend Dx)
  | _ => Dx = []

/-- **A typed configuration**, with the declared types `T`, for the typing `Γo` of the context
    it returns to: the statements still to run are `StmtsTyped` under typings that extend `Γo` and
    that `T` is compatible with, every environment's store is typed by `T`, and a sequence
    context's statements are typed with the declarations of the statement before them. -/
@[expose] def CfgTyped (c : ExploreCfg) (T : Std.TreeMap CoreIdent LMonoTy identCmp) :
    VarTyping Expression → StmtConfig c → Prop
  | Γo, @IConfig.stmt _ (symLang c) _ s ρ =>
      ∃ Γ D, TypingSub Γo Γ ∧ TypingCompat T Γ ∧ StmtsTyped Γ D [s] ∧
      StoreT T (@IStore.get _ (symLang c) _ (@IEnv.store _ (symLang c) ρ))
  | Γo, @IConfig.stmts _ (symLang c) _ ss ρ =>
      ∃ Γ D, TypingSub Γo Γ ∧ TypingCompat T Γ ∧ StmtsTyped Γ D ss ∧
      StoreT T (@IStore.get _ (symLang c) _ (@IEnv.store _ (symLang c) ρ))
  | Γo, @IConfig.terminal _ (symLang c) _ ρ => TypingCompat T Γo ∧
      StoreT T (@IStore.get _ (symLang c) _ (@IEnv.store _ (symLang c) ρ)) ∧
      ∃ D : List Expression.Ident, ∀ x ty, Γo x = some ty → x ∈ D
  | Γo, @IConfig.exiting _ (symLang c) _ _ ρ => TypingCompat T Γo ∧
      StoreT T (@IStore.get _ (symLang c) _ (@IEnv.store _ (symLang c) ρ)) ∧
      ∃ D : List Expression.Ident, ∀ x ty, Γo x = some ty → x ∈ D
  | Γo, @IConfig.block _ (symLang c) _ _ _ inner => CfgTyped c T Γo inner
  | Γo, @IConfig.seq _ (symLang c) _ inner rest => ∃ Γ D Dx, TypingSub Γo Γ ∧
      (∀ p ∈ Dx, Γ p.1 = none) ∧ StmtsTyped (Γ.extend Dx) D rest ∧ CfgTyped c T Γ inner ∧
      SeqPending c T Γ Dx inner
  | Γo, @IConfig.seqs _ (symLang c) _ inner _ => CfgTyped c T Γo inner

/-- With nothing declared, the statement before a sequence context's statements leaves them
    typed as they are. -/
private theorem pend_nil {c : ExploreCfg} {T : Std.TreeMap CoreIdent LMonoTy identCmp}
    {Γ : VarTyping Expression} {k : StmtConfig c} (h : CfgTyped c T Γ k) : SeqPending c T Γ [] k
        := by
  letI := symLang c
  cases k with
  | stmt => exact Or.inl rfl
  | terminal => exact (extend_nil Γ).symm ▸ h.1
  | _ => rfl

section Typed

variable {c : ExploreCfg} {F : Lambda.Factory CoreLParams}

/-- Resolving a guard keeps the declared types and `PathT`. -/
private theorem ft_resolveGuard {T : Std.TreeMap CoreIdent LMonoTy identCmp} (fuel : Nat)
    (env : @IEnv Expression (symLang c)) (g : ExprOrNondet Expression) :
    Ft c T (@resolveGuard Expression ForkM _ _ (symLang c) _ (forkEffects c) _ _ fuel env g)
      (fun _ => True) := by
  cases g with
  | det e =>
    unfold resolveGuard
    dsimp only [InterpMeter.evalE_unmetered]
    split
    · split
      · exact Triple.pure _ fun _ _ => trivial
      · exact Triple.pure _ fun _ _ => trivial
      · exact ft_branch _ _ _
    · exact Triple.throw _
  | nondet =>
    unfold resolveGuard
    dsimp only
    refine Triple.bindV (ft_choose _ _ _ _) fun v _ => ?_
    split
    · exact Triple.pure _ fun _ _ => trivial
    · exact Triple.pure _ fun _ _ => trivial
    · exact Triple.throw _

/-- The parts of `StmtsTyped` of a one-statement list. -/
private theorem listTy_single {Γ : VarTyping Expression} {D : List Expression.Ident}
    {s : Statement} (h : StmtsTyped Γ D [s]) :
    Stmt.rhsTyped Expression.Typed Γ s ∧ Stmt.fvarTypesWellAnnotated Γ s ∧
      PassiveVC.Stmt.NoShadow D s ∧ ∀ x ty, Γ x = some ty → x ∈ D := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [Block.rhsTyped, Block.fvarTypesWellAnnotated, PassiveVC.Block.NoShadow,
    and_true] at h1 h2 h3
  exact ⟨h1, h2, h3, h4⟩

/-- A one-statement list is `StmtsTyped` when its statement's parts are. -/
private theorem listTy_of_single {Γ : VarTyping Expression} {D : List Expression.Ident}
    {s : Statement} (h1 : Stmt.rhsTyped Expression.Typed Γ s)
    (h2 : Stmt.fvarTypesWellAnnotated Γ s) (h3 : PassiveVC.Stmt.NoShadow D s)
    (h4 : ∀ x ty, Γ x = some ty → x ∈ D) : StmtsTyped Γ D [s] := by
  refine ⟨?_, ?_, ?_, h4⟩ <;>
    simp only [Block.rhsTyped, Block.fvarTypesWellAnnotated, PassiveVC.Block.NoShadow,
      and_true] <;> assumption

/-- **A typed step**: one `stepInterp` step from a configuration typed by `T0`, known to the
    known-names layer (`CfgIn`), keeps the declared types after its declaration and `PathT`,
    and gives configurations typed by those types for the same context typing. -/
private theorem ft_stepInterp {T0 : Std.TreeMap CoreIdent LMonoTy identCmp} {n : NameSet}
    (hTK : TKeys c.pre T0) (fuel : Nat) (k : StmtConfig c) :
    ∀ {Γo : VarTyping Expression}, CfgTyped c T0 Γo k → CfgIn c F n k →
      Ft c (typesAfter c T0 k)
        (@stepInterp Expression Command ForkM _ _ _ (symLang c) _ _ (forkEffects c) _ _
          (symStepCmd c) fuel k)
        (fun k' => CfgTyped c (typesAfter c T0 k) Γo k') := by
  letI := symLang c
  induction k with
  | stmt stmt env =>
    intro Γo hk hin
    obtain ⟨Γ, D, hsub, hc, hl, hσ⟩ := hk
    obtain ⟨h1, h2, h3, h4⟩ := listTy_single hl
    cases stmt with
    | cmd cmd =>
      have hin' : Stmt.allSubstmts (stmtOKA c.pre F) (.cmd cmd) = true ∧ EnvIn c F n env := hin
      rw [Stmt.allSubstmts_cmd] at hin'
      exact (ft_cmdLeaf fuel env cmd hc hl hσ hin'.2 hTK hin'.1).post
        fun k _ ⟨σ', hk, hst, hcT, _⟩ => by
          subst hk
          exact ⟨compat_mono hsub hcT, hst, D, fun x ty hx => h4 x ty (hsub x ty hx)⟩
    | block l body md =>
      exact Triple.pure _ fun _ _ => ⟨Γ, D, hsub, hc, ⟨h1, h2, h3, h4⟩, hσ⟩
    | ite g t e md =>
      refine Triple.bindV (ft_resolveGuard fuel env g) fun b _ => Triple.pure _ fun _ _ => ?_
      obtain ⟨-, ht1, he1⟩ := h1
      obtain ⟨-, ht2, he2⟩ := h2
      obtain ⟨ht3, he3⟩ := h3
      split
      · exact ⟨Γ, D, hsub, hc, ⟨ht1, ht2, ht3, h4⟩, hσ⟩
      · exact ⟨Γ, D, hsub, hc, ⟨he1, he2, he3, h4⟩, hσ⟩
    | loop g m i body md =>
      refine Triple.bindV (ft_resolveGuard fuel env g) fun b _ => Triple.pure _ fun _ _ => ?_
      split
      · refine ⟨Γ, D, [], hsub, (fun p hp => by cases hp), ?_, ⟨Γ, D, fun _ _ h => h, hc,
          ⟨h1, h2.2.2.2, h3, h4⟩, hσ⟩, rfl⟩
        rw [extend_nil]
        exact listTy_of_single h1 h2 h3 h4
      · exact ⟨compat_mono hsub hc, hσ, D, fun x ty hx => h4 x ty (hsub x ty hx)⟩
    | exit l md =>
      exact Triple.pure _ fun _ _ => ⟨compat_mono hsub hc, hσ, D, fun x ty hx => h4 x ty
          (hsub x ty hx)⟩
  | stmts ss env =>
    intro Γo hk _
    obtain ⟨Γ, D, hsub, hc, hl, hσ⟩ := hk
    match ss with
    | [] =>
      exact Triple.pure _ fun _ _ => ⟨compat_mono hsub hc, hσ, D, fun x ty hx => hl.2.2.2 x ty
          (hsub x ty hx)⟩
    | [s] => exact Triple.pure _ fun _ _ => ⟨Γ, D, hsub, hc, hl, hσ⟩
    | s :: s' :: rest =>
      refine Triple.pure _ fun _ _ => ⟨Γ, PassiveVC.Stmt.scopeDefs s ++ D, Stmt.typedDefinedVars s,
          hsub,
        ?_, ?_, ⟨Γ, D, fun _ _ h => h, hc, ?_, hσ⟩, Or.inr rfl⟩
      · obtain ⟨-, -, h3, h4⟩ := hl
        intro p hp
        cases hΓ : Γ p.1 with
        | none => rfl
        | some ty =>
          refine absurd (h4 _ _ hΓ) ?_
          simp only [PassiveVC.Block.NoShadow] at h3
          cases s with
          | cmd cmd => exact h3.1 _ (typedDefinedVars_scope _ p hp)
          | _ => cases hp
      · obtain ⟨h1, h2, h3, h4⟩ := hl
        simp only [Block.rhsTyped, Block.fvarTypesWellAnnotated, PassiveVC.Block.NoShadow]
          at h1 h2 h3
        refine ⟨h1.2, h2.2, h3.2, fun x ty hx => ?_⟩
        rcases extend_cases hx with ⟨p, hp, rfl⟩ | hx
        · exact List.mem_append_left _ (typedDefinedVars_scope s p hp)
        · exact List.mem_append_right _ (h4 x ty hx)
      · obtain ⟨h1, h2, h3, h4⟩ := hl
        simp only [Block.rhsTyped, Block.fvarTypesWellAnnotated, PassiveVC.Block.NoShadow]
          at h1 h2 h3
        exact listTy_of_single h1.1 h2.1 h3.1 h4
  | terminal => intro Γo hk _; exact Triple.pure _ fun _ _ => hk
  | exiting => intro Γo hk _; exact Triple.pure _ fun _ _ => hk
  | seq inner rest ih =>
    intro Γo hk hin
    obtain ⟨Γ, D, Dx, hsub, hfr, hl, hik, hp⟩ := hk
    cases inner with
    | terminal env =>
      obtain ⟨-, hσ, -⟩ := hik
      exact Triple.pure _ fun _ _ => ⟨Γ.extend Dx, D, fun x ty hx => extend_sub hfr x ty
          (hsub x ty hx), hp,
        hl, hσ⟩
    | exiting l env =>
      obtain ⟨hc, hσ, D', hD'⟩ := hik
      exact Triple.pure _ fun _ _ => ⟨compat_mono hsub hc, hσ, D', fun x ty hx => hD' x ty
          (hsub x ty hx)⟩
    | stmt s env =>
      rcases hp with rfl | rfl
      · exact Triple.bindV (ih hik hin.1) fun k' hk' => Triple.pure _ fun _ _ =>
          ⟨Γ, D, [], hsub, (fun p hp => by cases hp), hl, hk', pend_nil hk'⟩
      · cases s with
        | cmd cmd =>
          obtain ⟨Γ', D', hsub', hc', hl', hσ'⟩ := hik
          have hin' : Stmt.allSubstmts (stmtOKA c.pre F) (.cmd cmd) = true ∧ EnvIn c F n env :=
            hin.1
          rw [Stmt.allSubstmts_cmd] at hin'
          show Ft c _ (symStepCmd c fuel env cmd >>= fun k' => pure _) _
          refine Triple.bindV (ft_cmdLeaf fuel env cmd hc' hl' hσ' hin'.2 hTK hin'.1)
            fun k' ⟨σ', hk', hst, hcT, hcx⟩ => Triple.pure _ fun _ _ => ?_
          subst hk'
          refine ⟨Γ, D, _, hsub, hfr, hl, ⟨compat_mono hsub' hcT, hst, D', fun x ty hx =>
            (listTy_single hl').2.2.2 x ty (hsub' x ty hx)⟩, ?_⟩
          exact compat_mono (extend_mono hsub') hcx
        | _ =>
          exact Triple.bindV (ih hik hin.1) fun k' hk' => Triple.pure _ fun _ _ =>
            ⟨Γ, D, [], hsub, (fun p hp => by cases hp), hl, hk', pend_nil hk'⟩
    | _ =>
      cases hp
      exact Triple.bindV (ih hik hin.1) fun k' hk' => Triple.pure _ fun _ _ =>
        ⟨Γ, D, [], hsub, (fun p hp => by cases hp), hl, hk', pend_nil hk'⟩
  | seqs inner k ih =>
    intro Γo hk hin
    cases inner with
    | terminal env =>
      obtain ⟨hc, hσ, D', hD'⟩ := hk
      cases k with
      | zero => exact Triple.pure _ fun _ _ => ⟨Γo, D', fun _ _ h => h, hc, ⟨trivial, trivial,
          trivial, hD'⟩, hσ⟩
      | succ k => exact Triple.pure _ fun _ _ => ⟨Γo, D', fun _ _ h => h, hc, ⟨trivial, trivial,
          trivial, hD'⟩, hσ⟩
    | exiting l env =>
      cases k <;> exact Triple.pure _ fun _ _ => hk
    | _ =>
      refine Triple.bindV (ih hk hin) fun i hi => ?_
      cases i <;> exact Triple.pure _ fun _ _ => hi
  | block label frame inner ih =>
    intro Γo hk hin
    cases inner with
    | terminal env =>
      obtain ⟨hc, hσ, hD⟩ := hk
      exact Triple.pure _ fun _ _ => ⟨hc, storeT_exit frame _ hσ, hD⟩
    | exiting l env =>
      obtain ⟨hc, hσ, hD⟩ := hk
      show Ft c _ (if label = some l then pure _ else pure _) _
      split
      · exact Triple.pure _ fun _ _ => ⟨hc, storeT_exit frame _ hσ, hD⟩
      · exact Triple.pure _ fun _ _ => ⟨hc, storeT_exit frame _ hσ, hD⟩
    | _ =>
      exact Triple.bindV (ih hk hin.2) fun k' hk' => Triple.pure _ fun _ _ => hk'

end Typed

/-! ## The explorer's runs keep the tree's definitions typed -/

/-- Every definition at a point of the tree, a node's start or an obligation's, is `DefTy`. -/
@[expose] def NodesT (nodes : Array Node) : Prop :=
  ∀ (i : Nat) n, nodes[i]? = some n →
    (∀ d ∈ n.startDefs, DefTy d) ∧ ∀ o ∈ n.obls.toList, ∀ d ∈ o.defs, DefTy d

/-- `NodesT` depends only on the nodes' parts. -/
private theorem NodesT.strip {a b : Array Node} (h : Strip a b) (hb : NodesT b) : NodesT a := by
  intro i n hi
  obtain ⟨m, hm, he⟩ := h.get hi
  obtain ⟨-, h2, h3, -, -⟩ := strip_eq he
  have h2' : m.startDefs = n.startDefs := congrArg Prod.snd h2
  rw [← h2', ← h3]
  exact hb i m hm

section Loop

variable {scfg : ExploreCfg} {σ : Type}

/-- What a path still to run keeps, for the typing `Γ0` of the procedure's entry: its
    configuration is typed by its declared types, it is `PathT`, and no declared type is a
    symbol's. -/
private def LiveT (scfg : ExploreCfg) (Γ0 : VarTyping Expression)
    (k : StmtConfig scfg × PathState) : Prop :=
  CfgTyped scfg k.2.types Γ0 k.1 ∧ PathT k.2 ∧ TKeys scfg.pre k.2.types

/-- The explorer's state keeps every path still to run `LiveT` and the tree `NodesT`. -/
private def TyInv (Γ0 : VarTyping Expression) (s : DState (StmtConfig scfg) σ) : Prop :=
  (∀ k ∈ s.liveKeys, LiveT scfg Γ0 (k.1, k.2.1)) ∧ NodesT s.nodes

/-- `TyInv` carries over to a state with the same tree up to status and the same paths still to
    run up to order. -/
private theorem TyInv.transfer {Γ0 : VarTyping Expression} {s u : DState (StmtConfig scfg) σ}
    (hn : Strip u.nodes s.nodes) (hk : u.liveKeys.Perm s.liveKeys) (h : TyInv Γ0 s) :
    TyInv Γ0 u :=
  ⟨fun k hk' => h.1 k (hk.mem_iff.1 hk'), h.2.strip hn⟩

/-- The declared types after a step input are `typesAfter`. -/
private theorem stepInput_types_eq (k : StmtConfig scfg) (st : PathState) (seed : Nat) :
    (stepInput (structuredShape scfg) k st seed).types = typesAfter scfg st.types k := by
  cases h : (structuredShape scfg).declares k with
  | none => simp only [stepInput, typesAfter, h]
  | some p => obtain ⟨x, ty⟩ := p; simp only [stepInput, typesAfter, h]

/-- The declared types after a configuration known to the known-names layer declares its
    variable name no symbol. -/
private theorem tKeys_typesAfter {F : Lambda.Factory CoreLParams} {n : NameSet} {k : StmtConfig
    scfg}
    {T0 : Std.TreeMap CoreIdent LMonoTy identCmp} (h : CfgIn scfg F n k)
    (hT : TKeys scfg.pre T0) : TKeys scfg.pre (typesAfter scfg T0 k) := by
  intro y τ hy
  simp only [typesAfter] at hy
  split at hy
  · rename_i x mty hdec
    by_cases hyx : x = y
    · subst hyx
      obtain ⟨ty0, e, md, env, hd, -⟩ := declares_spec hdec
      have h1 := cfgIn_deepest h hd
      rw [Stmt.allSubstmts_cmd] at h1
      simp only [stmtOKA, cmdOKA, Bool.and_eq_true, Bool.not_eq_true'] at h1
      exact h1.1.1
    · rw [Std.TreeMap.getElem?_insert, ite_eq_right (mt Std.LawfulEqCmp.eq_of_compare hyx)] at hy
      exact hT y τ hy
  · exact hT y τ hy

/-- Every outcome of a structured step from a `LiveT` path known to the known-names layer is
    `PathT`, and a continuing one, without its obligations, is `LiveT`. -/
private theorem structured_step_typed {Γ0 : VarTyping Expression} {F : Lambda.Factory CoreLParams}
    {n : NameSet} (fuel : Nat) (k : StmtConfig scfg) (st : PathState) (seed : Nat)
    (hk : LiveT scfg Γ0 (k, st)) (hin : CfgIn scfg F n k) :
    ∀ o ∈ (structuredShape scfg).step fuel k scfg (stepInput (structuredShape scfg) k st seed),
      PathT o.2 ∧ ∀ k', o.1 = .ok k' → LiveT scfg Γ0 (k', { o.2 with segment := [] }) := by
  obtain ⟨hc, hp, hT⟩ := hk
  intro o ho
  have hst : PathT (stepInput (structuredShape scfg) k st seed) :=
    ⟨hp.defs, (fun _ h => by cases h), hp.memo⟩
  obtain ⟨⟨h1, h2⟩, -, h3⟩ :=
    ft_stepInterp hT fuel k hc hin _ trivial ⟨stepInput_types_eq k st seed, hst⟩ o ho
  refine ⟨h2, fun k' hk' => ⟨?_, ⟨h2.defs, (fun _ h => by cases h), h2.memo⟩, ?_⟩⟩
  · show CfgTyped scfg o.2.types Γ0 k'
    rw [h1]; exact h3 k' hk'
  · show TKeys scfg.pre o.2.types
    rw [h1]; exact tKeys_typesAfter hin hT

/-- Under the policy that never merges, advancing a `LiveT` path known to the known-names layer
    keeps `TyInv`. -/
private theorem stepPath_typed {R : Run scfg (StmtConfig scfg) σ}
    (hsh : R.sh = structuredShape scfg) (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) {Γ0 : VarTyping Expression} (s : DState (StmtConfig scfg) σ)
    (e : Entry (StmtConfig scfg) σ) (hs : s.WF) (he : ∀ j ∈ e.joins, j.fork < s.waiting.size)
    (hI : TyInv Γ0 s) (hE : LiveT scfg Γ0 (e.cfg, e.st)) {F : Lambda.Factory CoreLParams}
    {n : NameSet} (hin : CfgIn scfg F n e.cfg) :
    TyInv Γ0 (stepPath R s e) := by
  have hend : ∀ status, TyInv Γ0 (endPath R s e status) := fun status => by
    obtain ⟨hn, -, hl⟩ := endPath_keys hpol hcol s e status hs
    exact hI.transfer (hn ▸ strip_setStatus _ _ _) hl
  unfold stepPath
  split
  · exact hend _
  · split
    · exact hend _
    · rename_i b _
      dsimp only
      generalize houts : R.sh.step (b + 1) e.cfg scfg (stepInput R.sh e.cfg e.st s.next)
        = outs
      split
      · exact hend _
      have hO : ∀ x ∈ outs, PathT x.2 ∧
          ∀ k', x.1 = .ok k' → LiveT scfg Γ0 (k', { x.2 with segment := [] }) := by
        intro x hx
        rw [← houts, hsh] at hx
        exact structured_step_typed (b + 1) e.cfg e.st s.next hE hin x hx
      have hw2 : (recordStep R s e outs).WF := hs
      obtain ⟨_, hw3, _, hj3⟩ := openJoin_ok R.sh (recordStep R s e outs) e outs hw2 he
      obtain ⟨hn3, _, hk3⟩ := openJoin_tree R.sh (recordStep R s e outs) e outs
      generalize hoj : openJoin R.sh (recordStep R s e outs) e outs = oj at hw3 hj3 hn3 hk3
      obtain ⟨s3, mkJoin⟩ := oj
      dsimp only at hw3 hj3 hn3 hk3 ⊢
      have hn3' : s3.nodes = s.nodes := hn3
      have hk3' : s3.liveKeys = s.liveKeys := by unfold DState.liveKeys; rw [hk3]; rfl
      obtain ⟨c1, c2⟩ := placeInTree_content s.nodes e outs
      rw [hn3']
      generalize placeInTree s.nodes e outs = pt at c1 c2
      obtain ⟨nodes, targets⟩ := pt
      dsimp only at c1 c2 ⊢
      have hw4 : ({ s3 with nodes } : DState (StmtConfig scfg) σ).WF := hw3
      obtain ⟨-, -, -, f4⟩ := foldr_keys hpol hcol e b outs mkJoin s.nextRegion
        s3.waiting.size hj3 targets { s3 with nodes } hw4 rfl
      have f1 := foldr_strip hpol hcol e b outs mkJoin s.nextRegion s3.waiting.size hj3 targets
        { s3 with nodes } hw4 rfl
      generalize targets.foldr (placeTarget R e b outs mkJoin s.nextRegion) { s3 with nodes } = u
        at f1 f4 ⊢
      have hk4 : u.liveKeys.Perm
          (targets.flatMap (fun t => outKeys e.st.pc t.1 t.2.1 t.2.2.1) ++ s.liveKeys) := by
        have : ({ s3 with nodes } : DState (StmtConfig scfg) σ).liveKeys = s3.liveKeys := rfl
        rw [this, hk3'] at f4
        exact f4
      refine ⟨fun k hk => ?_, NodesT.strip f1 ?_⟩
      · rcases List.mem_append.1 (hk4.mem_iff.1 hk) with h | h
        · obtain ⟨t, ht, hkt⟩ := List.mem_flatMap.1 h
          obtain ⟨c', ho, rfl⟩ := mem_outKeys hkt
          exact (hO (t.1, t.2.1) (c2 t ht)).2 c' ho
        · exact hI.1 k h
      · intro j n' hj
        rcases c1 j n' hj with ⟨n0, hn, hst, hob⟩ | ⟨t, ht, hst, hob⟩
        · have hst' : n'.startDefs = n0.startDefs := congrArg Prod.snd hst
          refine ⟨hst' ▸ (hI.2 j n0 hn).1, fun o ho d hd => ?_⟩
          rcases hob o ho with h | ⟨t, ht, h⟩
          · exact (hI.2 j n0 hn).2 o h d hd
          · exact (hO t ht).1.segment o h d hd
        · have hst' : n'.startDefs = t.2.defs := congrArg Prod.snd hst
          exact ⟨fun d hd => (hO t ht).1.defs d (hst' ▸ hd),
            fun o ho d hd => (hO t ht).1.segment o (hob o ho) d hd⟩

/-- Under the policy that never merges, the explorer's loop over a structured body keeps the
    tree's definitions typed to its end, alongside the scoping and annotation invariants. -/
private theorem go_typed {R : Run scfg (StmtConfig scfg) σ}
    (hsh : R.sh = structuredShape scfg) (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) {B : NameSet} {Γ0 : VarTyping Expression} :
    ∀ (fuel : Nat) (s : DState (StmtConfig scfg) σ), s.WF →
      (∃ G Dg, ScopeInvG B G s ∧ TypG G Dg s) → TyInv Γ0 s →
      NodesT (exploreWith.go R.sh R finT fuel s).result.nodes := by
  have hfin : ∀ (s : DState (StmtConfig scfg) σ) status, TyInv Γ0 s →
      NodesT (markUnfinished R.sh s status true).nodes := fun s status hI =>
    hI.2.strip (markUnfinished_strip _ _ _)
  intro fuel
  induction fuel with
  | zero =>
    intro s _ _ hT
    simp only [exploreWith.go, hcol]
    exact hfin s _ hT
  | succ fuel ih =>
    intro s hs hI hT
    simp only [exploreWith.go, hcol]
    split
    · exact hfin s _ hT
    · split
      · split
        · exact hT.2
        · obtain ⟨G, Dg, hI, hTy⟩ := hI
          obtain ⟨hn, -, hl⟩ := releaseWaiting_live (·.key) (fun _ _ => rfl) s hs
          exact ih _ (releaseWaiting_ok s hs).2
            ⟨G, Dg, hI.transfer (hn ▸ Strip.refl _) hl (releaseWaiting_frame s).2,
              hTy.transfer (hn ▸ Strip.refl _) hl (releaseWaiting_frame s).2
                (releaseWaiting_dead s)⟩
            (hT.transfer (hn ▸ Strip.refl _) hl)
      · rename_i e rest hwork
        obtain ⟨G, Dg, hI, hTy⟩ := hI
        let s0 : DState (StmtConfig scfg) σ := { s with work := rest }
        have hls : s.liveKeys = e.key :: s0.liveKeys := by
          simp [DState.liveKeys, DState.live, hwork, s0]
        have hs0 : s0.WF := ⟨hs.1, fun x hx => hs.2 x (by
          simp only [DState.live, hwork, List.mem_append, List.mem_cons, s0] at hx ⊢
          rcases hx with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h)⟩
        have he : ∀ j ∈ e.joins, j.fork < s0.waiting.size :=
          hs.2 e (by simp [DState.live, hwork])
        obtain ⟨h1, h2, h3, h4, h5⟩ := hI
        have hI0 : ScopeInvG B G s0 :=
          ⟨h1, h2, fun k hk => h3 k (hls ▸ List.mem_cons_of_mem _ hk), h4, h5⟩
        obtain ⟨t1, t2, t3, t4, t5⟩ := hTy
        have hT0 : TypG G Dg s0 :=
          ⟨fun k hk => t1 k (hls ▸ List.mem_cons_of_mem _ hk), t2, t3, t4, t5⟩
        have hE := h3 e.key (hls ▸ List.mem_cons_self ..)
        have hE7 := t1 e.key (hls ▸ List.mem_cons_self ..)
        have hTy0 : TyInv Γ0 s0 :=
          ⟨fun k hk => hT.1 k (hls ▸ List.mem_cons_of_mem _ hk), hT.2⟩
        have hEt := hT.1 e.key (hls ▸ List.mem_cons_self ..)
        obtain ⟨F, hin⟩ := hE.2.1
        have hcl0 : StepClosed R.sh (fun _ _ => False) (fun _ _ => False) :=
          fun _ _ h => h.elim
        obtain ⟨_, hw1, _⟩ := stepPath_ok hpol hcol hcl0 s0 e hs0 he
        obtain ⟨-, G', Dg', -, hI', hT'⟩ := stepPath_scope hsh hpol hcol s0 e hs0 he hI0 hT0 hE hE7
        exact ih _ hw1 ⟨G', Dg', hI', hT'⟩ (stepPath_typed hsh hpol hcol s0 e hs0 he hTy0 hEt hin)

/-- **The explorer's tree over a structured body has typed definitions** (`NodesT`): under the
    policy that never merges, from a start with no open joins, no choices, definitions,
    path condition or obligations and an empty memo, whose configuration names only names of a set
    of annotated names below the start's counter and is typed by its declared types for the typing
    `Γ0`, with `PathT` and declared types that name no symbol (`LiveT`), every definition at a point
    of the run's tree is `DefTy`. -/
private theorem exploreWith_structured_nodesT {maxSteps : Nat}
    {start : Entry (StmtConfig scfg) σ} {cl : ExplorerClient σ} {proc : String} {B : NameSet}
    (hj : start.joins = []) (hpc : start.st.pc = [])
    (hch : start.st.choices = []) (hdefs : start.st.defs = []) (hseg : start.st.segment = [])
    (hmemo : MemoSound start.st.memo start.st.defs) (hB : KnownFunctional B)
    (hBb : ∀ p, B p → ∃ k < start.st.next, ∃ nm, p.1 = symIdent scfg.pre k nm)
    {F : Lambda.Factory CoreLParams} (hk : CfgIn scfg F (PathKnown B start.st) start.cfg)
    (htypes : ∀ (y : CoreIdent) (τ : LMonoTy), start.st.types[y]? = some τ → τ.IsGround)
    {Γ0 : VarTyping Expression} (hT : LiveT scfg Γ0 (start.cfg, start.st)) :
    NodesT (exploreWith (structuredShape scfg) maxSteps start cl .never proc).result.nodes := by
  have hKB : ∀ p, PathKnown B start.st p → B p := by
    intro p hp
    rcases hp with hp | ⟨e, he, -⟩ | ⟨d, hd, -⟩
    · exact hp
    · rw [hch] at he; cases he
    · rw [hdefs] at hd; cases hd
  have hroot : ∀ (k : Nat) (n : Node),
      (#[{ parent := none, cond := none }] : Array Node)[k]? = some n →
      k = 0 ∧ n = { parent := none, cond := none } := by
    intro k n hk
    cases k with
    | zero =>
      simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq] at hk
      exact ⟨rfl, hk.symm⟩
    | succ k => simp at hk
  have hm := go_typed (R := { sh := structuredShape scfg, cl, pol := .never, proc }) rfl rfl rfl
    (B := B) (Γ0 := Γ0) maxSteps
    { work := [{ start with node := 0 }], nodes := #[{ parent := none, cond := none }],
      next := start.st.next }
    ⟨rfl, fun x hx j hjx => by
      simp only [DState.live, List.flatten_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      subst hx; simp [hj] at hjx⟩
    ⟨B, fun _ => False, ⟨nsub_refl _, hBb, fun k hk => ?_, fun i n hi => ?_, fun d hd => ?_⟩,
      ⟨fun k hk d hd => ?_, fun d hd => ?_, fun p hp => hp.elim,
        ⟨fun x t t' h1 h2 => hB.1 x t t' (h1.resolve_right id) (h2.resolve_right id),
          fun p hp => hB.2 p (hp.resolve_right id)⟩, fun o ho => by simp at ho⟩⟩
    ⟨fun k hk => by
      simp only [DState.liveKeys, DState.live, List.flatten_nil, List.append_nil,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
      subst hk; exact hT, fun i n hi => by
      obtain ⟨-, rfl⟩ := hroot i n hi
      exact ⟨fun d hd => by simp at hd, fun o ho => by simp at ho⟩⟩
  · unfold exploreWith
    exact hm
  · simp only [DState.liveKeys, DState.live, List.flatten_nil, List.append_nil,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
    subst hk
    refine ⟨⟨(fun p hp => by simp [Entry.key, hpc] at hp),
      (fun o ho => by simp [Entry.key, hseg] at ho),
      (fun newer d older he => by
        simp only [Entry.key, hdefs] at he
        cases newer <;> simp at he), hmemo,
      ⟨fun x t t' h1 h2 => hB.1 x t t' (hKB _ h1) (hKB _ h2), fun p hp => hB.2 p (hKB _ hp)⟩,
      fun p hp => hBb p (hKB _ hp), htypes, fun d hd => by simp [Entry.key, hdefs] at hd⟩,
      ⟨F, hk⟩, fun x hx => ?_, Nat.le_refl _,
      ⟨(fun d hd => by simp [Entry.key, hdefs] at hd), by simp [Entry.key, hdefs]⟩,
      (fun d hd => by simp [Entry.key, hdefs] at hd)⟩
    obtain ⟨e, he, -⟩ := hx
    simp [Entry.key, hch] at he
  · obtain ⟨-, rfl⟩ := hroot i n hi
    refine ⟨⟨(fun p hp => by simp [Node.startSnap] at hp),
      (fun newer d older he => by simp [Node.startSnap] at he),
      ⟨(fun d hd => by simp [Node.startSnap] at hd), by simp [Node.startSnap]⟩⟩,
      (fun o ho => by simp at ho)⟩
  · obtain ⟨i, n, hi, hd⟩ := hd
    obtain ⟨-, rfl⟩ := hroot i n hi
    simp at hd
  · simp only [DState.liveKeys, DState.live, List.flatten_nil, List.append_nil,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
    subst hk
    simp [Entry.key, hdefs] at hd
  · obtain ⟨i, n, hi, hd⟩ := hd
    obtain ⟨-, rfl⟩ := hroot i n hi
    simp at hd

/-- **The tree of a structured procedure's run has typed definitions** (`NodesT`): under the
    policy that never merges, for a factory meeting the conditions of evaluator soundness, a
    procedure none of whose names the run's symbols could take (`ProcNamesFree`), statements
    that are `BlockOKA` for the run's prefix and typed under a typing `Γ0`
    of the procedure's entry (`StmtsTyped`) that its declared types (`procTypes`) are compatible
    with, from a start store typed by them, and with no declared type a symbol's. -/
theorem exploreProcWith_structured_nodesT {σ : Type} (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (F : Lambda.Factory CoreLParams) (p : Procedure)
    (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String) (tag : String)
    (free : Bool) {body : List Statement} {opq : Bool} (hb : p.body = .structured body opq)
    (hF : ExplorerFactoryOK F) (hfree : ProcNamesFree free p)
    (hsig : ∀ xt ∈ procFormals p, xt.2.IsGround)
    (htext : BlockOKA (procCfg cfg p extraNames tag free).pre F (p.contractWrapped body))
    {Γ0 : VarTyping Expression} {D : List Expression.Ident}
    (hl : StmtsTyped Γ0 D (p.contractWrapped body))
    (hc : TypingCompat (procTypes p) Γ0)
    (hst : StoreT (procTypes p) (@IStore.get _ (symLang (procCfg cfg p extraNames tag free)) _
      (procStartStore (procCfg cfg p extraNames tag free) p).1))
    (hTK : TKeys (procCfg cfg p extraNames tag free).pre (procTypes p)) :
    NodesT (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := .never) (procNamesFree := free)).result.nodes := by
  rw [contractWrapped_eq] at htext hl
  let c := procCfg cfg p extraNames tag free
  letI := symLang c
  have hss := procStartStore_syms c p
  have hbel := procStartStore_below cfg p extraNames tag free hfree
  let σ0 := @IStore.get _ (symLang c) _ (procStartStore c p).1
  let B : NameSet := fun q => ∃ x v, σ0 x = some v ∧ q ∈ LExpr.freeVars v
  have hBv : ∀ q, B q → ∃ k < (procStartStore c p).2, ∃ ty name,
      q = (symIdent c.pre k name, some ty) ∧
      ∀ x' v' ty' name', σ0 x' = some v' → v' = mkSym c.pre k ty' name' → ty' = ty := by
    intro q ⟨x, v, hv, hq⟩
    obtain ⟨k, hk, ty, name, rfl, hu⟩ := hss x v hv
    simp only [mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton] at hq
    exact ⟨k, hk, ty, name, hq, hu⟩
  have hB : KnownFunctional B := by
    refine ⟨fun x t t' h1 h2 => ?_, fun q hq => ?_⟩
    · obtain ⟨k, -, ty, name, he, hu⟩ := hBv _ h1
      obtain ⟨x2, v2, hv2, hq2⟩ := h2
      obtain ⟨k2, -, ty2, name2, rfl, -⟩ := hss x2 v2 hv2
      simp only [mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq] at hq2
      simp only [Prod.mk.injEq] at he
      have hkk := symIdent_index_inj _ _ _ _ _ (he.1.symm.trans hq2.1)
      subst hkk
      rw [he.2, hq2.2, hu x2 _ ty2 name2 hv2 rfl]
    · obtain ⟨x, v, hv, hq'⟩ := hq
      obtain ⟨k, ty, name, rfl, hg⟩ := procStartStore_ground c p hsig x v hv
      simp only [mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton] at hq'
      subst hq'
      exact ⟨ty, rfl, hg⟩
  have hKB : ∀ q, KnownNames B [] [] q → B q := by
    intro q hq
    rcases hq with hq | ⟨e, he, -⟩ | ⟨d, hd, -⟩
    · exact hq
    · cases he
    · cases hd
  unfold exploreProcWith
  simp only [hb]
  rw [addUnreached_nodes]
  exact exploreWith_structured_nodesT (B := B) rfl rfl rfl rfl rfl (MemoSound.empty _) hB
    (fun q hq => by
      obtain ⟨k, hk, _, name, rfl, _⟩ := hBv q hq
      exact ⟨k, hk, name, rfl⟩)
    ⟨htext, fun x v hv => ⟨(hbel x v hv).1, fun q hq => ⟨Or.inl ⟨x, v, hv, hq⟩,
      ((hbel x v hv).2 q hq).isSymName⟩⟩, hF,
      ⟨fun x t t' h1 h2 => hB.1 x t t' (hKB _ h1) (hKB _ h2), fun q hq => hB.2 q (hKB _ hq)⟩,
      rfl, fun x v hv => by
        obtain ⟨k, ty, name, rfl, -⟩ := procStartStore_ground c p hsig x v hv
        exact ⟨trivial, trivial⟩⟩ (procTypes_ground p hsig)
    ⟨⟨Γ0, D, fun _ _ h => h, hc, hl, hst⟩, ⟨(fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ _ _ _ h => by simp [Std.TreeMap.getD_emptyc] at h)⟩, hTK⟩

end Loop

end -- public section

end Core.SymExec
