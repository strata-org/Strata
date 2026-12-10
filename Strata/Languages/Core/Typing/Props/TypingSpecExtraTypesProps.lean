/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Typing.Props.TypingSpecProps
public import Strata.Languages.Core.Typing.Props.StatementTypeProps
import all Strata.Languages.Core.Typing.Spec.TypeSpecShared
import all Strata.Languages.Core.Typing.Spec.TypingSpec
import all Strata.DL.Lambda.LExprTypeEnv
import all Strata.DL.Lambda.Identifiers
import all Strata.DL.Imperative.Stmt
import all Strata.DL.Lambda.IdentifiersProps
import Strata.DL.Lambda.KnownTypesProps
import all Strata.DL.Lambda.LExprTypeEnvProps
import Strata.DL.Lambda.LTyWFCheckSound
import Strata.DL.Lambda.TypeFactoryProps
import Strata.Util.ExceptProps
import all Strata.DL.Lambda.TypeFactory
import Strata.Languages.Core.StatementProps

/-! # Typing in a context with more known types

A pass that adds type declarations to a program, such as `genOpaqueTypeParams`, which declares
an opaque type before each procedure it substitutes, types the declarations after them in a
context registering more types. Code typed in a context stays typed in a context that registers
more types, as long as it declares no type named like one of them.

## Key results

- `KnownTypesExtra X ks ks'`, `ContextExtra X C D`: `ks'` (the known types of `D`) holds those
  of `ks` (of `C`) and more, all named in `X`; every other field of `D` is that of `C`.
- `CmdWellTyped.extra`, `StatementsWellTyped.extra`, `ProcWellTyped.extra`,
  `FuncWellTyped.extra`, `DeclWellTyped.extra`: typing carries over from `C` to `D`.
- `ContextExtra.addMutualBlock`: adding a datatype block to both contexts keeps them related.
-/

public section

namespace Core.TypeSpec

open Lambda Imperative

/-! ## More known types -/

/-- `ks'` registers every type of `ks` at its arity, and every other name it registers is
    in `X`. -/
structure KnownTypesExtra (X : String → Prop) (ks ks' : Lambda.KnownTypes) : Prop where
  /-- Every type of `ks` is registered in `ks'` at the same arity. -/
  ext : KnownTypesExtends ks ks'
  /-- Every name `ks'` registers is registered in `ks` or in `X`. -/
  onlyX : ∀ n, n ∈ ks' → n ∈ ks ∨ X n

/-- Known types extend themselves. -/
theorem KnownTypesExtra.refl (X : String → Prop) (ks : Lambda.KnownTypes) :
    KnownTypesExtra X ks ks :=
  ⟨KnownTypesExtends.refl _, fun _ h => .inl h⟩

/-- Registering a name outside `X` keeps the extension. -/
theorem KnownTypesExtra.addWithError {X : String → Prop} {ks ks' m : Lambda.KnownTypes}
    {x : Identifier Nat} {f : Strata.Message} (h : KnownTypesExtra X ks ks') (hx : ¬ X x.name)
    (hadd : Identifiers.addWithError ks x f = .ok m) :
    ∃ m', Identifiers.addWithError ks' x f = .ok m' ∧ KnownTypesExtra X m m' := by
  have hnot : x.name ∉ ks := by
    intro hmem
    simp only [Identifiers.addWithError, Std.HashMap.containsThenInsertIfNew_fst,
      Std.HashMap.contains_iff_mem.mpr hmem, reduceIte, reduceCtorEq] at hadd
  have hnot' : x.name ∉ ks' := fun hmem => (h.onlyX _ hmem).elim hnot hx
  have hok : Identifiers.addWithError ks' x f = .ok (ks'.insertIfNew x.name x.metadata) :=
    Identifiers.addWithError_of_not_mem hnot'
  refine ⟨_, hok, ⟨fun n a hn => ?_, fun n hn => ?_⟩⟩
  · rw [Identifiers.addWithError_ok_eq hadd] at hn
    rw [Std.HashMap.getElem?_insertIfNew] at hn ⊢
    split at hn
    · rename_i hc
      have hn' : n = x.name := (beq_iff_eq.mp hc.1).symm
      subst hn'
      rw [ite_eq_left ⟨hc.1, hnot'⟩]; exact hn
    · have hc' : ¬ ((x.name == n) = true ∧ x.name ∉ ks') := by
        rintro ⟨hb, -⟩
        have hn' : n = x.name := (beq_iff_eq.mp hb).symm
        subst hn'
        exact hnot (Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [hn]; rfl))
      rw [ite_eq_right hc']
      exact h.ext n a hn
  · rcases Std.HashMap.mem_insertIfNew.mp hn with heq | hmem
    · exact .inl (Identifiers.addWithError_ok_eq hadd ▸
        Std.HashMap.mem_insertIfNew.mpr (.inl heq))
    · rcases h.onlyX n hmem with h1 | h2
      · exact .inl (Identifiers.addWithError_mem_mono hadd n h1)
      · exact .inr h2

/-- `D` is `C` with more known types, all named in `X`. -/
structure ContextExtra (X : String → Prop) (C D : LContext CoreLParams) : Prop where
  functions : D.functions = C.functions
  datatypes : D.datatypes = C.datatypes
  idents : D.idents = C.idents
  rigidTypeVars : D.rigidTypeVars = C.rigidTypeVars
  knownTypes : KnownTypesExtra X C.knownTypes D.knownTypes

/-- A context with more known types extends the context. -/
theorem ContextExtra.contextExtends {X : String → Prop} {C D : LContext CoreLParams}
    (h : ContextExtra X C D) : ContextExtends C D :=
  ⟨fun nm f hf => by rw [h.functions]; exact hf, h.knownTypes.ext⟩

/-- Every context is itself with more known types. -/
theorem ContextExtra.refl (X : String → Prop) (C : LContext CoreLParams) : ContextExtra X C C :=
  ⟨rfl, rfl, rfl, rfl, KnownTypesExtra.refl X _⟩

/-- Registering a type not named in `X` keeps the extension. -/
theorem ContextExtra.addKnownTypeWithError {X : String → Prop} {C C' D : LContext CoreLParams}
    {k : KnownType} {f : Strata.Message} (h : ContextExtra X C D) (hk : ¬ X k.name)
    (hadd : C.addKnownTypeWithError k f = .ok C') :
    ∃ D', D.addKnownTypeWithError k f = .ok D' ∧ ContextExtra X C' D' := by
  simp only [LContext.addKnownTypeWithError, bind, Except.bind] at hadd
  split at hadd
  · cases hadd
  · rename_i ks hks
    cases hadd
    obtain ⟨ks', hks', hext⟩ := h.knownTypes.addWithError (x := ⟨k.name, k.arity⟩) hk hks
    refine ⟨{ D with knownTypes := ks' }, ?_, ⟨h.functions, h.datatypes, h.idents,
      h.rigidTypeVars, hext⟩⟩
    simp only [LContext.addKnownTypeWithError, bind, Except.bind]
    unfold KnownTypes.addWithError
    rw [hks']

/-! ## Commands and statements -/

/-- A command typed in a context is typed in one with more known types. -/
theorem CmdWellTyped.extra {X : String → Prop} {C D : LContext CoreLParams} {ts ts' : TypeScopes}
    {c : Cmd Expression} (hD : ContextExtra X C D) (h : CmdWellTyped C ts c ts') :
    CmdWellTyped D ts c ts' := by
  have he := fun {ts e mty} (h : ExprWellTyped C ts e mty) =>
    h.of_contextExtends hD.contextExtends
  cases h with
  | init_det x xty e mty md _ hf hnfv hxty hwk hexpr heq =>
    exact .init_det _ x _ e mty md _ hf hnfv hxty (hwk.mono hD.knownTypes.ext) (he hexpr) heq
  | init_nondet x xty mty md _ hf hxty hwk heq =>
    exact .init_nondet _ x _ mty md _ hf hxty (hwk.mono hD.knownTypes.ext) heq
  | set_det x mty e md _ hf hexpr heq => exact .set_det _ x mty e md _ hf (he hexpr) heq
  | set_nondet x mty md _ hf heq => exact .set_nondet _ x mty md _ hf heq
  | assert l e md _ hexpr heq => exact .assert _ l e md _ (he hexpr) heq
  | assume l e md _ hexpr heq => exact .assume _ l e md _ (he hexpr) heq
  | cover l e md _ hexpr heq => exact .cover _ l e md _ (he hexpr) heq

mutual

/-- **A statement without calls typed in a context is typed in one with more known types**, all
    named in `X`, ending in a context with the same extra types, when no type it declares is named
    in `X` or in `Y`, and every type the new program declares is declared by the old one or named
    in `Y`. -/
theorem StatementWellTyped.extra {X : String → Prop} {P P' : Program}
    {C C' D : LContext CoreLParams} {ts ts' : TypeScopes} {L : List String} {s : Statement}
    (hD : ContextExtra X C D) (hnc : Statement.noCalls s = true)
    (hX : ∀ tc ∈ Stmt.localTypeDecls s, ¬ X tc.name)
    {Y : String → Prop}
    (hP : ∀ n ∈ programNamesOfKind P' .type, n ∈ programNamesOfKind P .type ∨ Y n.name)
    (hY : ∀ tc ∈ Stmt.localTypeDecls s, ¬ Y tc.name)
    (h : StatementWellTyped P C ts L s C' ts') :
    ∃ D', StatementWellTyped P' D ts L s D' ts' ∧ ContextExtra X C' D' :=
  match h with
  | .cmd _ _ _ c _ hc => by
    obtain ⟨c', rfl⟩ := exists_baseCmd_of_noCalls hnc
    cases hc with
    | cmd _ _ hc' => exact ⟨D, .cmd _ _ _ _ _ (.cmd _ _ _ (hc'.extra hD)), hD⟩
  | .block _ _ _ _ _ label body md _ hl hb heq => by
    obtain ⟨_, hb', -⟩ := StatementsWellTyped.extra hD (noCalls_block hnc)
      (fun tc htc => hX tc (by simpa [Stmt.localTypeDecls] using htc))
      hP (fun tc htc => hY tc (by simpa [Stmt.localTypeDecls] using htc)) hb
    exact ⟨D, .block _ _ _ _ _ _ _ _ _ hl hb' heq, hD⟩
  | .ite_det _ _ _ _ _ _ _ cond thenb elseb md _ hc ht he heq => by
    obtain ⟨hnt, hne⟩ := noCalls_ite hnc
    obtain ⟨_, ht', -⟩ := StatementsWellTyped.extra hD hnt
      (fun tc htc => hX tc (by simp [Stmt.localTypeDecls, htc]))
      hP (fun tc htc => hY tc (by simp [Stmt.localTypeDecls, htc])) ht
    obtain ⟨_, he', -⟩ := StatementsWellTyped.extra hD hne
      (fun tc htc => hX tc (by simp [Stmt.localTypeDecls, htc]))
      hP (fun tc htc => hY tc (by simp [Stmt.localTypeDecls, htc])) he
    exact ⟨D, .ite_det _ _ _ _ _ _ _ _ _ _ _ _ (hc.of_contextExtends hD.contextExtends) ht' he'
      heq, hD⟩
  | .ite_nondet _ _ _ _ _ _ _ thenb elseb md _ ht he heq => by
    obtain ⟨hnt, hne⟩ := noCalls_ite hnc
    obtain ⟨_, ht', -⟩ := StatementsWellTyped.extra hD hnt
      (fun tc htc => hX tc (by simp [Stmt.localTypeDecls, htc]))
      hP (fun tc htc => hY tc (by simp [Stmt.localTypeDecls, htc])) ht
    obtain ⟨_, he', -⟩ := StatementsWellTyped.extra hD hne
      (fun tc htc => hX tc (by simp [Stmt.localTypeDecls, htc]))
      hP (fun tc htc => hY tc (by simp [Stmt.localTypeDecls, htc])) he
    exact ⟨D, .ite_nondet _ _ _ _ _ _ _ _ _ _ _ ht' he' heq, hD⟩
  | .loop _ _ _ _ _ guard measure invariants body md _ hg hm hi hb heq => by
    obtain ⟨_, hb', -⟩ := StatementsWellTyped.extra hD (noCalls_loop hnc)
      (fun tc htc => hX tc (by simpa [Stmt.localTypeDecls] using htc))
      hP (fun tc htc => hY tc (by simpa [Stmt.localTypeDecls] using htc)) hb
    exact ⟨D, .loop _ _ _ _ _ _ _ _ _ _ _
      (fun g hgd => (hg g hgd).of_contextExtends hD.contextExtends)
      (fun m hmd => (hm m hmd).of_contextExtends hD.contextExtends)
      (fun p hp => (hi p hp).of_contextExtends hD.contextExtends) hb' heq, hD⟩
  | .exit _ _ _ label md _ hl heq => ⟨D, .exit _ _ _ _ _ _ hl heq, hD⟩
  | .typeDecl _ _ _ _ tc md _ hn' hadd heq => by
    obtain ⟨D', hadd', hD'⟩ :=
      hD.addKnownTypeWithError (hX tc (by simp [Stmt.localTypeDecls])) hadd
    refine ⟨D', .typeDecl _ _ _ _ _ _ _ (fun n hn => ?_) hadd' heq, hD'⟩
    rcases hP n hn with h1 | h2
    · exact hn' n h1
    · exact fun he => hY tc (by simp [Stmt.localTypeDecls]) (he ▸ h2)

/-- **A statement list without calls typed in a context is typed in one with more known types**
    (`StatementWellTyped.extra`). -/
theorem StatementsWellTyped.extra {X : String → Prop} {P P' : Program}
    {C C' D : LContext CoreLParams} {ts ts' : TypeScopes} {L : List String} {ss : List Statement}
    (hD : ContextExtra X C D) (hnc : Statements.noCalls ss = true)
    (hX : ∀ tc ∈ Block.localTypeDecls ss, ¬ X tc.name)
    {Y : String → Prop}
    (hP : ∀ n ∈ programNamesOfKind P' .type, n ∈ programNamesOfKind P .type ∨ Y n.name)
    (hY : ∀ tc ∈ Block.localTypeDecls ss, ¬ Y tc.name)
    (h : StatementsWellTyped P C ts L ss C' ts') :
    ∃ D', StatementsWellTyped P' D ts L ss D' ts' ∧ ContextExtra X C' D' :=
  match h with
  | .nil _ _ _ _ heq => ⟨D, .nil _ _ _ _ heq, hD⟩
  | .cons _ _ _ _ _ _ _ s rest hs hr => by
    obtain ⟨hn1, hn2⟩ := noCalls_cons hnc
    obtain ⟨D1, hs', hD1⟩ := StatementWellTyped.extra hD hn1
      (fun tc htc => hX tc (by simp [Block.localTypeDecls, htc]))
      hP (fun tc htc => hY tc (by simp [Block.localTypeDecls, htc])) hs
    obtain ⟨D2, hr', hD2⟩ := StatementsWellTyped.extra hD1 hn2
      (fun tc htc => hX tc (by simp [Block.localTypeDecls, htc]))
      hP (fun tc htc => hY tc (by simp [Block.localTypeDecls, htc])) hr
    exact ⟨D2, .cons _ _ _ _ _ _ _ _ _ hs' hr', hD2⟩

end

/-! ## Procedures and functions -/

/-- A procedure without calls typed in a context is typed in one with more known types, all named
    in `X`, under a program every type of which the old program declares or `Y` names, when no
    type its body declares is named in `X` or `Y`. -/
theorem ProcWellTyped.extra {X : String → Prop} {P P' : Program} {C D : LContext CoreLParams}
    {ts : TypeScopes} {proc : Procedure} (hD : ContextExtra X C D)
    (hncs : ∀ ss o, proc.body = .structured ss o → Statements.noCalls ss = true)
    (hncg : ∀ g o, proc.body = .cfg g o → ∀ t b, g.blocks.lookup t = some b →
      ∀ c ∈ b.cmds, ∃ c', c = .cmd c')
    (hX : ∀ ss o, proc.body = .structured ss o → ∀ tc ∈ Block.localTypeDecls ss, ¬ X tc.name)
    {Y : String → Prop}
    (hP : ∀ n ∈ programNamesOfKind P' .type, n ∈ programNamesOfKind P .type ∨ Y n.name)
    (hY : ∀ ss o, proc.body = .structured ss o → ∀ tc ∈ Block.localTypeDecls ss, ¬ Y tc.name)
    (h : ProcWellTyped P C ts proc) : ProcWellTyped P' D ts proc where
  inputsNodup := h.inputsNodup
  outputsNodup := h.outputsNodup
  oldNamesFresh := h.oldNamesFresh
  inoutTypesEqual := h.inoutTypesEqual
  typeArgsNodup := h.typeArgsNodup
  noUndeclaredVars := h.noUndeclaredVars
  annotTyVarsBound := h.annotTyVarsBound
  signatureWellKinded ty hty' := (h.signatureWellKinded ty hty').mono hD.knownTypes.ext
  modRights := h.modRights
  preconditionsTyped c hc := (h.preconditionsTyped c hc).of_contextExtends hD.contextExtends
  postconditionsTyped c hc := (h.postconditionsTyped c hc).of_contextExtends hD.contextExtends
  bodyTyped := by
    have hbt := h.bodyTyped
    cases hb : proc.body with
    | structured ss o =>
      rw [hb] at hbt
      cases hbt with
      | structured _ _ _ _ hss =>
        obtain ⟨_, hss', -⟩ :=
          hss.extra hD (hncs ss o hb) (hX ss o hb) hP (hY ss o hb)
        exact .structured _ _ _ _ hss'
    | cfg g o =>
      rw [hb] at hbt
      cases hbt with
      | cfg _ R Γ _ hcfg =>
        refine .cfg _ R Γ _ (hcfg.map (fun t b hlk c hc ts ts' hct => ?_)
          (fun _ _ he => he.of_contextExtends hD.contextExtends) hD.contextExtends.knownTypes
          (Factory.isGroundConstr_mono hD.contextExtends.functions))
        obtain ⟨c', rfl⟩ := hncg g o hb t b hlk c hc
        cases hct with
        | cmd _ _ hc' => exact .cmd _ _ _ (hc'.extra hD)
    | abstract => exact .abstract

/-- A function typed in a context is typed in one with more known types. -/
theorem FuncWellTyped.extra {X : String → Prop} {C D : LContext CoreLParams} {ts : TypeScopes}
    {func : Function} (hD : ContextExtra X C D) (h : FuncWellTyped C ts func) :
    FuncWellTyped D ts func where
  inputsNodup := h.inputsNodup
  typeArgsNodup := h.typeArgsNodup
  noUndeclaredVars := h.noUndeclaredVars
  typeArgsInSignature := h.typeArgsInSignature
  signatureWellKinded ty hty := (h.signatureWellKinded ty hty).mono hD.knownTypes.ext
  bodyTyped b hb := (h.bodyTyped b hb).of_contextExtends hD.contextExtends
  measureOnlyRecursive := h.measureOnlyRecursive
  measureTyped m hm := by
    have hmt := h.measureTyped m hm
    cases m with
    | fvar md x ty =>
      obtain ⟨ty', hfind, hor⟩ := hmt
      refine ⟨ty', hfind, ?_⟩
      rcases hor with hint | ⟨n, args, hty, hdt, he⟩
      · exact .inl (hint.of_contextExtends hD.contextExtends)
      · exact .inr ⟨n, args, hty, by rw [hD.datatypes]; exact hdt,
          he.of_contextExtends hD.contextExtends⟩
    | _ => exact hmt.of_contextExtends hD.contextExtends
  preconditionsTyped p hp := (h.preconditionsTyped p hp).of_contextExtends hD.contextExtends
  axiomsTyped ax hax := (h.axiomsTyped ax hax).of_contextExtends hD.contextExtends
  annotsScoped := h.annotsScoped
  notConstr := h.notConstr

/-! ## Datatypes -/

/-- Registering the datatypes of a block, none named in `X`, keeps the extension. -/
private theorem KnownTypesExtra.foldlM_add {X : String → Prop} :
    ∀ (block : List (LDatatype Unit)) {ks ks' m : Lambda.KnownTypes},
      KnownTypesExtra X ks ks' → (∀ d ∈ block, ¬ X d.name) →
      block.foldlM (fun ks (d : LDatatype Unit) => ks.add d.toKnownType) ks = .ok m →
      ∃ m', block.foldlM (fun ks (d : LDatatype Unit) => ks.add d.toKnownType) ks' = .ok m' ∧
        KnownTypesExtra X m m'
  | [], _, _, _, h, _, hm => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hm
    subst hm
    exact ⟨_, rfl, h⟩
  | d :: rest, ks, ks', m, h, hX, hm => by
    simp only [List.foldlM_cons, bind, Except.bind] at hm
    split at hm
    · cases hm
    · rename_i k1 hk1
      obtain ⟨k1', hk1', h1⟩ := h.addWithError (hX d List.mem_cons_self) hk1
      obtain ⟨m', hm', h'⟩ := KnownTypesExtra.foldlM_add rest h1
        (fun e he => hX e (List.mem_cons_of_mem _ he)) hm
      refine ⟨m', ?_, h'⟩
      simp only [List.foldlM_cons, bind, Except.bind]
      unfold Identifiers.add
      rw [hk1']
      exact hm'

/-- **Adding a datatype block whose datatypes are not named in `X` keeps the extension**: it
    succeeds in the context with more known types, ending in one with the same extra types. -/
theorem ContextExtra.addMutualBlock {X : String → Prop} {C C' D : LContext CoreLParams}
    {block : MutualDatatype Unit} (hD : ContextExtra X C D) (hX : ∀ d ∈ block, ¬ X d.name)
    (h : C.addMutualBlock block = .ok C') :
    ∃ D', D.addMutualBlock block = .ok D' ∧ ContextExtra X C' D' := by
  obtain ⟨hfresh, ds, fgen, fs, ks, hds, hfgen, hfs, hks, rfl⟩ :=
    LContext.addMutualBlock_ok_eq C C' block h
  obtain ⟨ks', hks', hext⟩ := KnownTypesExtra.foldlM_add block hD.knownTypes hX hks
  have hds' : TypeFactory.addMutualBlock D.datatypes block D.knownTypes = .ok ds := by
    rw [hD.datatypes]
    exact TypeFactory.addMutualBlock_mono _ _ block _ _ hD.knownTypes.ext hds
  refine ⟨{ D with datatypes := ds, functions := fs, knownTypes := ks' }, ?_,
    ⟨rfl, rfl, hD.idents, hD.rigidTypeVars, hext⟩⟩
  simp only [LContext.addMutualBlock, bind, Except.bind, hds', hfgen, hD.functions, hfs, hks']
  rw [List.forIn_ok_of_yield]
  intro d hd
  have hnot : KnownTypes.containsName D.knownTypes d.name = false := by
    cases hc : KnownTypes.containsName D.knownTypes d.name with
    | false => rfl
    | true =>
      exfalso
      rw [KnownTypes.containsName_eq_true_iff_mem] at hc
      rcases hD.knownTypes.onlyX _ hc with h1 | h2
      · exact hfresh d hd ((KnownTypes.containsName_eq_true_iff_mem _ _).mpr h1)
      · exact hX d hd h2
  simp only [hnot, Bool.false_eq_true, reduceIte]
  rfl

/-! ## Declarations -/

/-- Adding functions to a context with more known types, as to the context, keeps the
    extension. -/
private theorem ContextExtra.factoryExtendedBy {X : String → Prop}
    {C C' D : LContext CoreLParams} {fs : List (LFunc CoreLParams)} (hD : ContextExtra X C D)
    (h : FactoryExtendedBy (fun f g => g = f) C C' fs) :
    FactoryExtendedBy (fun f g => g = f) D { D with functions := C'.functions } fs ∧
      ContextExtra X C' { D with functions := C'.functions } := by
  refine ⟨⟨rfl, rfl, rfl, rfl, fun nm g hg => ?_, h.contains_new, fun nm hnm => ?_⟩,
    ⟨rfl, ?_, ?_, ?_, ?_⟩⟩
  · rw [hD.functions] at hg; exact h.preserves_old nm g hg
  · rw [hD.functions]; exact h.no_other nm hnm
  · rw [h.datatypes_eq]; exact hD.datatypes
  · rw [h.idents_eq]; exact hD.idents
  · rw [h.rigidTypeVars_eq]; exact hD.rigidTypeVars
  · rw [h.knownTypes_eq]; exact hD.knownTypes

/-- **A declaration typed in a context is typed in one with more known types**, all named in
    `X`, ending in a context with the same extra types, when no type it declares, at the top
    level or in a procedure body, is named in `X`, a procedure of it makes no call, and every
    type the new program declares is declared by the old one or named in `Y`, which no type a
    procedure body of it declares is. -/
theorem DeclWellTyped.extra {X : String → Prop} {P P' : Program}
    {C C' D : LContext CoreLParams} {ts : TypeScopes} {d : Decl} (hD : ContextExtra X C D)
    {Y : String → Prop}
    (hP : ∀ n ∈ programNamesOfKind P' .type, n ∈ programNamesOfKind P .type ∨ Y n.name)
    (hcon : ∀ tc md, d = .type (.con tc) md → ¬ X tc.name)
    (hsyn : ∀ syn md, d = .type (.syn syn) md → ¬ X syn.name)
    (hdata : ∀ b md, d = .type (.data b) md → ∀ dt ∈ b, ¬ X dt.name)
    (hproc : ∀ proc md, d = .proc proc md →
      (∀ ss o, proc.body = .structured ss o → Statements.noCalls ss = true ∧
        (∀ tc ∈ Block.localTypeDecls ss, ¬ X tc.name) ∧
        ∀ tc ∈ Block.localTypeDecls ss, ¬ Y tc.name) ∧
      (∀ g o, proc.body = .cfg g o → ∀ t b, g.blocks.lookup t = some b →
        ∀ c ∈ b.cmds, ∃ c', c = .cmd c'))
    (h : DeclWellTyped P C ts d C') :
    ∃ D', DeclWellTyped P' D ts d D' ∧ ContextExtra X C' D' := by
  cases h with
  | type_con _ _ tc md hadd =>
    obtain ⟨D', hadd', hD'⟩ := hD.addKnownTypeWithError (hcon tc md rfl) hadd
    exact ⟨D', .type_con _ _ _ _ _ hadd', hD'⟩
  | type_syn _ syn md hwf hnot hres =>
    refine ⟨D, .type_syn _ _ _ _ hwf ?_ ?_, hD⟩
    · intro hc
      rw [KnownTypes.containsName_eq_true_iff_mem] at hc
      rcases hD.knownTypes.onlyX _ hc with h1 | h2
      · exact hnot ((KnownTypes.containsName_eq_true_iff_mem _ _).mpr h1)
      · exact hsyn syn md rfl h2
    · refine ResolvedTyWF.of_knownTypes_contains (fun k hk => ?_) hres
      rw [KnownTypes.contains_iff_getElem?] at hk ⊢
      exact hD.knownTypes.ext _ _ hk
  | type_data _ _ block md hadd =>
    obtain ⟨D', hadd', hD'⟩ := hD.addMutualBlock (hdata block md rfl) hadd
    exact ⟨D', .type_data _ _ _ _ _ hadd', hD'⟩
  | ax _ a md he hv =>
    exact ⟨D, .ax _ _ _ _ (he.of_contextExtends hD.contextExtends) hv, hD⟩
  | lemma _ l md he hnd hv =>
    exact ⟨D, .lemma _ _ _ _ (he.of_contextExtends hD.contextExtends) hnd hv, hD⟩
  | distinct _ l es md hes hv =>
    obtain ⟨mty, hmty⟩ := hes
    exact ⟨D, .distinct _ _ _ _ _ ⟨mty, fun e he => (hmty e he).of_contextExtends
      hD.contextExtends⟩ hv, hD⟩
  | proc _ proc md hp =>
    obtain ⟨hs, hg⟩ := hproc proc md rfl
    exact ⟨D, .proc _ _ _ _ (hp.extra hD (fun ss o hb => (hs ss o hb).1) hg
      (fun ss o hb => (hs ss o hb).2.1) hP (fun ss o hb => (hs ss o hb).2.2)), hD⟩
  | func _ _ func md hnr hnotin hfwt hfe =>
    obtain ⟨hfe', hD'⟩ := hD.factoryExtendedBy hfe
    exact ⟨_, .func _ _ _ _ _ hnr (by rw [hD.functions]; exact hnotin) (hfwt.extra hD) hfe',
      hD'⟩
  | recFuncBlock Cstub _ _ funcs md stubs fullFuncs hne hnotin hinl hstubs hfull hstub hfe
      hfwt hrec =>
    obtain ⟨hstub', hDstub⟩ := hD.factoryExtendedBy hstub
    obtain ⟨hfe', hD'⟩ := hD.factoryExtendedBy hfe
    exact ⟨_, .recFuncBlock _ _ _ _ _ _ _ _ hne
      (fun f hf => by rw [hD.functions]; exact hnotin f hf) hinl hstubs hfull hstub' hfe'
      (fun f hf => (hfwt f hf).extra hDstub) hrec, hD'⟩

end Core.TypeSpec
