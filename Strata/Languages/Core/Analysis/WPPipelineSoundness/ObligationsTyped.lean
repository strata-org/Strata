/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness
import all Strata.Languages.Core.ObligationExtraction
import all Strata.Languages.Core.Verifier
import all Strata.Languages.Core.Program
import all Strata.Languages.Core.Typing.Spec.TypeSpecShared
import all Strata.Languages.Core.Typing.Spec.TypingSpec
import all Strata.Languages.Core.Analysis.WPPipelineSoundness
import all Strata.DL.Imperative.EvalContext
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryProps
import Strata.DL.Lambda.LExprTypeEnvProps
import Strata.DL.Lambda.TypeFactoryProps
import Strata.DL.Lambda.KnownTypesProps
import Strata.Languages.Core.Typing.Props.TypingSpecProps
import Strata.Languages.Core.Typing.Props.ProgramTypeProps
import Strata.Languages.Core.ObligationExtractionProps
import Strata.Util.HMaps

/-! # The verification conditions of the last segment type-check

On a program in `Inv .final`, every verification condition obligation extraction reads type-checks
over the runtime factory of the state's factory extended with all the program's declarations
(`extractedObligationsWellTyped`, which proves `ExtractedObligationsWellTypedObligation`).

The program, with each procedure closed over some variables (`closeProcs`), is well typed over
the state's factory (`TypedOverState`); closing a procedure changes neither what obligation
extraction reads off it nor the runtime factory (`closeProcs_extract`). Each declaration is typed
in a context whose functions are found where the runtime factory of the declarations before it
finds them (`declWellTyped_getElem?_functions`), so every one of these contexts is extended by
the context with the runtime factory of the whole program. Obligation extraction walks the
declarations and procedure bodies; an axiom or `distinct` declaration it records is typed with no
variables in scope, an `assume` or `init` it records is typed in the scopes of the statement,
and those scopes only grow along the walk (`extractGo_typed`). So the assumptions and goal of the
obligation of an `assert` or `cover` type-check in the scopes of that statement, and those of a
lemma with no variable in scope (`OblTypedIn`). Pruning unused definitions only
drops assumptions.

Key theorem: `extractedObligationsWellTyped`. -/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Lambda Imperative TypeSpec ObligationExtraction

/-! ## Runtime factories -/

/-- A declaration keeps every function a factory finds. -/
private theorem addToRuntimeFactory_getElem? {F : Lambda.Factory CoreLParams} {n : String}
    {g : LFunc CoreLParams} (d : Decl) (h : F[n]? = some g) :
    (d.addToRuntimeFactory F)[n]? = some g := by
  rw [Decl.addToRuntimeFactory_eq, FactoryG.getElem?_foldl_pushIfNew, h]; rfl

/-- A declaration adds the same functions to factories that find the same functions. -/
private theorem addToRuntimeFactory_congr {F G : Lambda.Factory CoreLParams}
    (h : ∀ n : String, F[n]? = G[n]?) (d : Decl) (n : String) :
    (d.addToRuntimeFactory F)[n]? = (d.addToRuntimeFactory G)[n]? := by
  rw [Decl.addToRuntimeFactory_eq, Decl.addToRuntimeFactory_eq, FactoryG.getElem?_foldl_pushIfNew,
    FactoryG.getElem?_foldl_pushIfNew, h]

/-- The runtime factory of declarations keeps every function its base finds. -/
private theorem runtimeFactoryOf_getElem? {n : String} {g : LFunc CoreLParams} :
    ∀ (ds : List Decl) {F : Lambda.Factory CoreLParams}, F[n]? = some g →
      (runtimeFactoryOf F ds)[n]? = some g
  | [], _, h => h
  | d :: ds, _, h => runtimeFactoryOf_getElem? ds (addToRuntimeFactory_getElem? d h)

/-- A context extended by the functions `L` finds each name where pushing `L` onto its factory
    does. -/
private theorem factoryExtendedBy_getElem? {C C' : LContext CoreLParams}
    {L : List (LFunc CoreLParams)} (h : FactoryExtendedBy (fun f g => g = f) C C' L)
    (n : String) : C'.functions[n]? = (L.foldl FactoryG.pushIfNew C.functions)[n]? := by
  rw [FactoryG.getElem?_foldl_pushIfNew]
  cases hC : C.functions[n]? with
  | some g => exact h.preserves_old n g hC
  | none =>
    cases hL : L.find? (fun f => f.name.name == n) with
    | some f =>
      obtain ⟨g, hg, hgf⟩ := h.contains_new f (List.mem_of_find?_eq_some hL)
      have hn : f.name.name = n := by simpa using List.find?_some hL
      subst hgf hn
      exact hg
    | none =>
      cases hC' : C'.functions[n]? with
      | none => rfl
      | some g =>
        rcases h.no_other n ((FactoryG.mem_iff_getElem?_isSome _ _).2 (by simp [hC'])) with hm | hm
        · have hs := (FactoryG.mem_iff_getElem?_isSome _ _).1 hm
          rw [hC] at hs
          cases hs
        · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hm
          simpa using List.find?_eq_none.1 hL f hf

/-- **A declaration's typing adds to its context the functions it adds to a runtime factory.** -/
theorem declWellTyped_getElem?_functions {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeScopes} {d : Decl} (h : DeclWellTyped P C ts d C') (n : String) :
    C'.functions[n]? = (d.addToRuntimeFactory C.functions)[n]? := by
  cases h with
  | type_con =>
    rename_i hadd
    rw [addKnownTypeWithError_functions_eq _ _ _ _ hadd]; rfl
  | type_data =>
    rename_i hadd
    obtain ⟨fgen, hfgen, hl⟩ := LContext.addMutualBlock_functions_toList hadd
    simp only [Decl.addToRuntimeFactory, hfgen, FactoryG.append, ← Array.foldl_toList,
      FactoryG.getElem?_eq_find? C'.functions, hl, List.find?_append]
    rw [FactoryG.getElem?_foldl_pushIfNew, FactoryG.getElem?_eq_find? C.functions]
  | func =>
    rename_i hext
    exact factoryExtendedBy_getElem? hext n
  | recFuncBlock =>
    rename_i hfull _hs _hrec _hty hext
    subst hfull
    rw [factoryExtendedBy_getElem? hext n]
    simp [Decl.addToRuntimeFactory, Decl.addFunctionsToFactory, List.foldl_map]
  | _ => rfl

/-- The known types a declaration list ends with extend those it starts with. -/
private theorem declsWellTyped_knownTypesExtends {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeScopes} {ds : List Decl} (h : DeclsWellTyped P C ts ds C') :
    KnownTypesExtends C.knownTypes C'.knownTypes := by
  induction h with
  | nil => exact KnownTypesExtends.refl _
  | cons _ _ _ _ _ _ hd _ ih => exact (DeclWellTyped.contextExtends hd).knownTypes.trans ih

/-! ## Typed obligations -/

/-- **An obligation type-checks in `C`**: its assumptions and its goal type-check in one set of
    variable scopes. -/
private def OblTypedIn (C : LContext CoreLParams) (ob : ProofObligation Expression) : Prop :=
  ∃ ts, (∀ e ∈ ob.assumptions.flatten, PathEntryWellTyped C ts e) ∧
    ExprWellTyped C ts ob.obligation .bool

/-- A path-condition entry typed in some scopes is typed in scopes extending them. -/
private theorem PathEntryWellTyped.mono {C : LContext CoreLParams} {ts ts' : TypeScopes}
    (h : ScopeExtends ts ts') :
    ∀ {e : PathConditionEntry Expression}, PathEntryWellTyped C ts e → PathEntryWellTyped C ts' e
  | .assumption .., he => ExprWellTyped.of_scopeExtends h he
  | .varDecl .., ⟨mty, h1, h2, h3⟩ =>
    ⟨mty, h1, h _ _ h2, fun e he => ExprWellTyped.of_scopeExtends h (h3 e he)⟩
  | .distinct .., ⟨mty, h1⟩ => ⟨mty, fun e he => ExprWellTyped.of_scopeExtends h (h1 e he)⟩

/-- The scopes with no variable are extended by any scopes. -/
private theorem scopeExtends_of_empty {ts : TypeScopes} (hts : ∀ x, ts.find? x = none)
    (ts' : TypeScopes) : ScopeExtends ts ts' := fun x _ hx => by simp [hts x] at hx

/-! ## The statement walk -/

/-- A typed statement that is a plain command has the command typed, between the same scopes. -/
private theorem cmd_typed {P : Program} {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {L : List String} {c : Cmd Expression}
    (h : StatementWellTyped P C ts L (.cmd (.cmd c)) ts') : CmdWellTyped C ts c ts' := by
  cases h with | cmd => rename_i h; cases h with | cmd => rename_i h; exact h

/-- A typed nondeterministic `ite` has both branches typed from the scopes it starts in. -/
private theorem ite_typed {P : Program} {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {L : List String} {t e : Statements} {md}
    (h : StatementWellTyped P C ts L (.ite .nondet t e md) ts') :
    (∃ tt, StatementsWellTyped P C ts L t tt) ∧ ∃ te, StatementsWellTyped P C ts L e te := by
  cases h with | ite_nondet => rename_i ht he _; exact ⟨⟨_, ht⟩, ⟨_, he⟩⟩

/-- The obligation captured from one scope `r` has the entries of `r` as assumptions. -/
private theorem mem_consume_single {r : PathCondition Expression}
    {e : PathConditionEntry Expression}
    (h : e ∈ (RevPathConditions.consume (P := Expression) ⟨[r]⟩).flatten) : e ∈ r := by
  simpa [RevPathConditions.consume] using h

/-- **The statement walk captures typed obligations.** From one scope `r` of entries typed in
    `ts`, on statements typed in a context `C` that `D` extends, every obligation the walk adds to
    `acc` type-checks in `D`. -/
private theorem extractGo_typed {P : Program} {C D : LContext CoreLParams}
    (hCD : ContextExtends C D) (ss : Statements) :
    ∀ (r : PathCondition Expression) (ts ts' : TypeScopes) (L : List String)
      (acc obs : Array (ProofObligation Expression)),
      extractGo ⟨[r]⟩ ss acc = .ok obs → StatementsWellTyped P C ts L ss ts' →
      (∀ e ∈ r, PathEntryWellTyped D ts e) → (∀ ob ∈ acc, OblTypedIn D ob) →
      ∀ ob ∈ obs, OblTypedIn D ob := by
  match ss with
  | [] =>
    exact fun _ _ _ _ _ _ h _ _ hacc => Except.ok.inj ((extractGo.eq_1 ..).symm.trans h) ▸ hacc
  | s :: rest =>
    intro r ts ts'' L acc obs h hty hr hacc
    cases hty with
    | cons =>
    rename_i ts₁ hs hrest
    have hext := StatementWellTyped.scopeExtends hs
    have hr₁ : ∀ e ∈ r, PathEntryWellTyped D ts₁ e := fun e he => (hr e he).mono hext
    unfold extractGo at h
    split at h
    · refine extractGo_typed hCD rest r ts₁ ts'' L _ obs h hrest hr₁ fun ob hob => ?_
      rcases Array.mem_push.1 hob with hob | rfl
      · exact hacc ob hob
      · cases cmd_typed hs with
        | assert =>
          rename_i he _heq
          exact ⟨ts, fun e he' => hr e (mem_consume_single he'),
            ExprWellTyped.of_contextExtends hCD he⟩
    · refine extractGo_typed hCD rest r ts₁ ts'' L _ obs h hrest hr₁ fun ob hob => ?_
      rcases Array.mem_push.1 hob with hob | rfl
      · exact hacc ob hob
      · cases cmd_typed hs with
        | check =>
          rename_i he _heq
          exact ⟨ts, fun e he' => hr e (mem_consume_single he'),
            ExprWellTyped.of_contextExtends hCD he⟩
    · refine extractGo_typed hCD rest r ts₁ ts'' L _ obs h hrest hr₁ fun ob hob => ?_
      rcases Array.mem_push.1 hob with hob | rfl
      · exact hacc ob hob
      · cases cmd_typed hs with
        | cover =>
          rename_i he _heq
          exact ⟨ts, fun e he' => hr e (mem_consume_single he'),
            ExprWellTyped.of_contextExtends hCD he⟩
    · refine extractGo_typed hCD rest (_ :: r) ts₁ ts'' L acc obs h hrest ?_ hacc
      refine List.forall_mem_cons.2 ⟨?_, hr₁⟩
      cases cmd_typed hs with
      | assume =>
        rename_i he _heq
        exact ExprWellTyped.of_scopeExtends hext (ExprWellTyped.of_contextExtends hCD he)
    · rename_i thenSs elseSs _
      obtain ⟨thenObs, hthen, h⟩ := (Except.bind_is_ok _ _ _).1 h
      obtain ⟨elseObs, helse, h⟩ := (Except.bind_is_ok _ _ _).1 h
      rw [extractFromStatements_eq] at hthen helse
      obtain ⟨⟨_, ht⟩, ⟨_, he⟩⟩ := ite_typed hs
      refine extractGo_typed hCD rest r ts₁ ts'' L _ obs h hrest hr₁ fun ob hob => ?_
      exact (Array.mem_append.1 hob).elim (fun h => (Array.mem_append.1 h).elim (hacc ob)
        (extractGo_typed hCD thenSs r ts _ L #[] thenObs hthen ht hr nofun ob))
        (extractGo_typed hCD elseSs r ts _ L #[] elseObs helse he hr nofun ob)
    · refine extractGo_typed hCD rest (_ :: r) ts₁ ts'' L acc obs h hrest ?_ hacc
      refine List.forall_mem_cons.2 ⟨?_, hr₁⟩
      cases cmd_typed hs with
      | init_det =>
        rename_i _e mty _hw he _hf _hn hxty heq
        refine ⟨mty, hxty, ?_, fun e' h' => ?_⟩
        · rw [Strata.Util.HMaps.Equiv.find? heq, Strata.Util.HMaps.find?_insert_self, hxty]
        · cases h'
          exact ExprWellTyped.of_scopeExtends hext (ExprWellTyped.of_contextExtends hCD he)
      | init_nondet =>
        rename_i mty _hw _hf hxty heq
        refine ⟨mty, hxty, ?_, fun e' h' => nomatch h'⟩
        rw [Strata.Util.HMaps.Equiv.find? heq, Strata.Util.HMaps.find?_insert_self, hxty]
    · cases h
  termination_by sizeOf ss

/-! ## The declaration walk -/

/-- **One declaration step records typed entries and captures typed obligations**, from a
    declaration typed in a context `C` that `D` extends, with no variable in scope. -/
private theorem extractDecl_typed {P : Program} {C C' D : LContext CoreLParams}
    {ts : TypeScopes} {d : Decl} (hd : DeclWellTyped P C ts d C') (hCD : ContextExtends C D)
    (hts : ∀ x, ts.find? x = none) {gpc gpc' : PathCondition Expression}
    {acc acc' : Array (ProofObligation Expression)}
    (h : extractDecl (gpc, acc) d = .ok (gpc', acc'))
    (hg : ∀ e ∈ gpc, PathEntryWellTyped D ts e) (hacc : ∀ ob ∈ acc, OblTypedIn D ob) :
    (∀ e ∈ gpc', PathEntryWellTyped D ts e) ∧ ∀ ob ∈ acc', OblTypedIn D ob := by
  cases hd with
  | ax =>
    rename_i _hann he
    simp only [extractDecl, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨List.forall_mem_cons.2 ⟨ExprWellTyped.of_contextExtends hCD he, hg⟩, hacc⟩
  | distinct =>
    rename_i _hann hes
    simp only [extractDecl, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨mty, hm⟩ := hes
    exact ⟨List.forall_mem_cons.2
      ⟨⟨mty, fun e he => ExprWellTyped.of_contextExtends hCD (hm e he)⟩, hg⟩, hacc⟩
  | lemma =>
    rename_i _hnd _hann he
    simp only [extractDecl, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hg, fun ob hob => ?_⟩
    rcases Array.mem_push.1 hob with hob | rfl
    · exact hacc ob hob
    · exact ⟨ts, fun e he' => hg e (mem_consume_single he'),
        ExprWellTyped.of_contextExtends hCD he⟩
  | proc =>
    rename_i hp
    simp only [extractDecl, bind, Except.bind] at h
    split at h
    · cases h
    rename_i ss hss
    split at h
    · cases h
    rename_i obs hobs
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hg, fun ob hob => (Array.mem_append.1 hob).elim (hacc ob) fun hob => ?_⟩
    rw [extractFromStatements_eq] at hobs
    simp only [procedureStatements, bind, Except.bind] at hss
    split at hss
    · cases hss
    have hbody := hp.bodyTyped
    split at hss
    · rename_i _ss _opq hbodyEq
      cases hss
      rw [hbodyEq] at hbody
      cases hbody with
      | structured =>
        rename_i hst
        exact extractGo_typed hCD _ gpc _ _ [] #[] obs hobs hst
          (fun e he => (hg e he).mono (scopeExtends_of_empty hts _)) nofun ob hob
    · cases hss
    · cases hss
      have hnil := Except.ok.inj ((extractGo.eq_1 ..).symm.trans hobs)
      subst hnil
      simp at hob
  | func =>
    simp only [extractDecl] at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hg, hacc⟩
    · cases h
  | recFuncBlock =>
    simp only [extractDecl] at h
    split at h
    · cases h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hg, hacc⟩
  | _ =>
    simp only [extractDecl, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hg, hacc⟩

/-- **The declaration walk captures typed obligations.** On declarations typed from a context
    whose functions are found where the runtime factory of `pre` over `base` finds them, every
    obligation the walk adds type-checks in the last context of the typing with the runtime factory
    of `pre ++ ds`. -/
private theorem foldlM_extractDecl_typed {P : Program} {Cf : LContext CoreLParams}
    {ts : TypeScopes} (hts : ∀ x, ts.find? x = none) {base : Lambda.Factory CoreLParams}
    {all : List Decl} {C : LContext CoreLParams} {ds : List Decl}
    (hds : DeclsWellTyped P C ts ds Cf) :
    ∀ pre, pre ++ ds = all →
      (∀ n : String, C.functions[n]? = (runtimeFactoryOf base pre)[n]?) →
      ∀ (gpc : PathCondition Expression) (acc : Array (ProofObligation Expression)) res,
      ds.foldlM extractDecl (gpc, acc) = .ok res →
      (∀ e ∈ gpc, PathEntryWellTyped { Cf with functions := runtimeFactoryOf base all } ts e) →
      (∀ ob ∈ acc, OblTypedIn { Cf with functions := runtimeFactoryOf base all } ob) →
      ∀ ob ∈ res.2, OblTypedIn { Cf with functions := runtimeFactoryOf base all } ob := by
  induction ds generalizing C with
  | nil =>
    intro _ _ _ gpc acc res h _ hacc
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact hacc
  | cons d ds ih =>
    cases hds with
    | cons =>
    rename_i C₁ hd hrest
    intro pre hpre hC gpc acc res h hg hacc
    simp only [List.foldlM_cons, bind, Except.bind] at h
    split at h
    · cases h
    rename_i st hst
    have hCD : ContextExtends C { Cf with functions := runtimeFactoryOf base all } :=
      ⟨fun n f hf => by
        rw [← hpre, runtimeFactoryOf, List.foldl_append]
        exact runtimeFactoryOf_getElem? (d :: ds) ((hC n).symm.trans hf),
       hd.contextExtends.knownTypes.trans
         (declsWellTyped_knownTypesExtends hrest : KnownTypesExtends _ Cf.knownTypes)⟩
    obtain ⟨hg', hacc'⟩ := extractDecl_typed hd hCD hts hst hg hacc
    refine ih hrest (pre ++ [d]) (by simp [← hpre]) (fun n => ?_) st.1 st.2 res h hg' hacc'
    rw [declWellTyped_getElem?_functions hd n, addToRuntimeFactory_congr hC d n]
    simp only [runtimeFactoryOf, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ## The verification conditions of `Inv .final` -/

/-- Pruning unused definitions keeps an obligation typed and keeps its kind. -/
private theorem prune_typed {D : LContext CoreLParams} {ob : ProofObligation Expression}
    (h : OblTypedIn D ob) :
    OblTypedIn D (pruneUnusedDefinitions ob) ∧ (pruneUnusedDefinitions ob).property = ob.property := by
  simp only [pruneUnusedDefinitions, pruneUnusedCSEDefinitions]
  split
  · exact ⟨h, rfl⟩
  · obtain ⟨ts, ha, hgoal⟩ := h
    refine ⟨⟨ts, fun e he => ha e ?_, hgoal⟩, rfl⟩
    simp only [List.mem_flatten, List.mem_map] at he ⊢
    obtain ⟨_, ⟨l, hl, rfl⟩, he⟩ := he
    exact ⟨l, hl, (List.mem_filter.1 he).1⟩

/-- Closing the procedures of a program changes neither what obligation extraction reads off
    its declarations, which is their bodies, nor the runtime factory they give, which their
    functions and datatypes make. -/
private theorem closeProcs_extract (vs : CoreIdent → @LMonoTySignature Unit) (p : Program)
    (base : Lambda.Factory CoreLParams) (init : PathCondition Expression ×
      Array (ProofObligation Expression)) :
    (closeProcs vs p).decls.foldlM extractDecl init = p.decls.foldlM extractDecl init ∧
      runtimeFactoryOf base (closeProcs vs p).decls = runtimeFactoryOf base p.decls := by
  simp only [closeProcs, runtimeFactoryOf, List.foldlM_map, List.foldl_map]
  constructor <;> congr 1 <;> funext acc d <;> cases d <;> rfl

/-- **The verification conditions of the last segment type-check**
    (`ExtractedObligationsWellTypedObligation`). -/
theorem extractedObligationsWellTyped : ExtractedObligationsWellTypedObligation := by
  intro s q obs hinv hobs ob hob _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hsep, -, -, -, vs, ⟨C0, hK, -, -, -, Cf, hds⟩,
    -⟩ := hinv
  simp only [obligationsOf, hsep] at hobs
  split at hobs
  · rename_i obs0 hex
    simp only [Except.ok.injEq] at hobs
    subst hobs
    obtain ⟨ob0, hob0, rfl⟩ := Array.mem_map.1 hob
    simp only [extractObligations, bind, Except.bind] at hex
    split at hex
    · cases hex
    split at hex
    · cases hex
    rename_i res hres
    cases hex
    have hts : ∀ x, Strata.Util.HMaps.find? ([] : TypeScopes) x = none := fun _ => rfl
    have hcl := closeProcs_extract vs q s.factory ([], #[])
    obtain ⟨ts, ha, hgoal⟩ := (prune_typed (foldlM_extractDecl_typed
      (all := (closeProcs vs q).decls) hts hds [] rfl (fun _ => rfl) [] #[] res
      (hcl.1.trans hres) nofun nofun ob0 hob0)).1
    rw [hcl.2] at ha hgoal
    exact ⟨{ Cf with functions := runtimeFactoryOf s.factory q.decls }, ts, rfl, hK.trans (declsWellTyped_knownTypesExtends hds : KnownTypesExtends _ Cf.knownTypes), ha, hgoal⟩
  · cases hobs

end Core.Specification.Analysis.WPPipeline

end -- public section
