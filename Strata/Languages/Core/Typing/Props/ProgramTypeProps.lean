/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Typing.Spec.ProgramTypeSpec
import all Strata.Languages.Core.Typing.Spec.ProgramTypeSpec
import all Strata.Languages.Core.Typing.Spec.TypeSpecShared
public import Strata.DL.Lambda.LExprTypeEnv
import all Strata.DL.Lambda.LExprTypeEnv
public import Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.FactoryProps
import Strata.Languages.Core.Typing.Spec.FunctionTypeSpec
public import Strata.Languages.Core.Typing.Props.CmdTypeSpecProps
import Strata.Languages.Core.Typing.Props.FactoryRegistrationProps
import Strata.Languages.Core.Typing.Props.ProcedureTypeProps
public import Strata.Languages.Core.Typing.Props.StatementTypeProps
import Strata.Languages.Core.Typing.Props.ProcSigAgreementProps
import Strata.Languages.Core.ProgramProps
import Strata.Languages.Core.Typing.Props.NamesWFProps
public import Strata.Languages.Core.Typing.Spec.NamesWF
import Strata.Languages.Core.Typing.Props.FunctionTypeProps
import Strata.Languages.Core.Typing.Props.DatatypeTypeProps
import all Strata.Languages.Core.Typing.Spec.ProcedureTypeSpec
import all Strata.Languages.Core.Procedure
import Strata.DL.Lambda.KnownTypesProps
import all Strata.Languages.Core.TypeDecl

/-! ## Properties of factory extension and declaration typing

Key theorems: `factoryExtendedBy_addFactoryFunction` and `factoryExtendedBy_foldl` (registering
functions with new names extends the context by exactly those functions), and
`DeclsHasType_transport` (declaration-list typing by the typechecker spec moves to a type scope
with the same lookups and aliases) and `DeclsWellTyped.of_find?` (the same for output typing).

For passes that rewrite procedure bodies: `ProgramWellTyped.of_rel₂` (a program whose
declarations are alike those of a well-typed program, position by position, is well typed when
each procedure is, in the context its counterpart is typed in, which extends the program's
context), with `ProcWellTyped.program_congr_calls` and `procedureCallsRel_of_alike` to carry a
procedure's typing to the new program and `ProcWellTyped.of_body` to type it with another
body. `ProgramWellTyped.of_bodyRel` specializes it to programs whose structured procedure bodies
are rewritten (`Decl.BodyRel`), leaving only the typing of each rewritten procedure. -/

namespace Core
namespace TypeSpec

open Lambda LExpr Imperative
open Strata.Util (HMaps)

public section

/-- Adding a function whose name is new to a type context extends it by exactly that function. -/
theorem factoryExtendedBy_addFactoryFunction (C : Expression.TyContext) (f : LFunc CoreLParams)
    (hfresh : f.name.name ∉ C.functions) :
    FactoryExtendedBy (fun f g => g = f) C (C.addFactoryFunction f) [f] := by
  unfold LContext.addFactoryFunction
  rw [dite_eq_right hfresh]
  refine { knownTypes_eq := rfl, datatypes_eq := rfl, idents_eq := rfl, rigidTypeVars_eq := rfl,
           preserves_old := ?_, contains_new := ?_, no_other := ?_ }
  · intro nm g h
    have hne : nm ≠ f.name.name := by
      intro heq
      exact hfresh (heq ▸ Factory.getElem?_some_implies_mem h)
    show (C.functions.push f hfresh)[nm]? = some g
    rw [Factory.push_mem_match, ite_eq_right hne]
    exact h
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    refine ⟨f, ?_, rfl⟩
    show (C.functions.push f hfresh)[f.name.name]? = some f
    rw [Factory.push_mem_match, ite_eq_left rfl]
  · intro nm h
    rcases (Factory.push_mem_iff C.functions f hfresh nm).mp h with heq | hmem
    · exact Or.inr (by simp [heq])
    · exact Or.inl hmem

/-- Folding the registration of functions with distinct names, all new to `C`, extends `C` by
    exactly those functions. -/
theorem factoryExtendedBy_foldl (C : Expression.TyContext) (l : List α)
    (g : α → LFunc CoreLParams) (hnodup : (l.map fun a => (g a).name.name).Nodup)
    (hfresh : ∀ a ∈ l, (g a).name.name ∉ C.functions) :
    FactoryExtendedBy (fun f e => e = f) C
      (l.foldl (fun C a => C.addFactoryFunction (g a)) C) (l.map g) := by
  induction l generalizing C with
  | nil =>
    refine { knownTypes_eq := rfl, datatypes_eq := rfl, idents_eq := rfl,
             rigidTypeVars_eq := rfl, preserves_old := fun _ _ h => h, contains_new := ?_,
             no_other := fun _ h => Or.inl h }
    intro x hx
    simp at hx
  | cons a t IH =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.foldl_cons, List.map_cons]
    have hstep := factoryExtendedBy_addFactoryFunction C (g a) (hfresh a List.mem_cons_self)
    have hfresh' : ∀ b ∈ t, (g b).name.name ∉ (C.addFactoryFunction (g a)).functions := by
      intro b hb hmem
      rcases hstep.no_other _ hmem with hC | hnew
      · exact hfresh b (List.mem_cons_of_mem a hb) hC
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hnew
        exact hnodup.1 (List.mem_map.mpr ⟨b, hb, hnew⟩)
    have hcomp := factoryExtendedBy_append hstep
      (IH (C.addFactoryFunction (g a)) hnodup.2 hfresh')
    simpa using hcomp

/-- Extension by exactly `entries` is extension by `newFuncs` under `agrees` when both have the
    same names and each new function agrees with its entry. -/
theorem FactoryExtendedBy.of_entries {agrees : LFunc CoreLParams → LFunc CoreLParams → Prop}
    {C C' : Expression.TyContext} {entries newFuncs : List (LFunc CoreLParams)}
    (h : FactoryExtendedBy (fun f e => e = f) C C' entries)
    (hnames : entries.map (·.name.name) = newFuncs.map (·.name.name))
    (hagree : ∀ f ∈ newFuncs, ∃ e ∈ entries, e.name.name = f.name.name ∧ agrees f e) :
    FactoryExtendedBy agrees C C' newFuncs := by
  refine { knownTypes_eq := h.knownTypes_eq, datatypes_eq := h.datatypes_eq,
           idents_eq := h.idents_eq, rigidTypeVars_eq := h.rigidTypeVars_eq,
           preserves_old := h.preserves_old, contains_new := ?_, no_other := ?_ }
  · intro f hf
    obtain ⟨e, he, hname, hagreeFE⟩ := hagree f hf
    obtain ⟨g, hg, hge⟩ := h.contains_new e he
    rw [hname, hge] at hg
    exact ⟨e, hg, hagreeFE⟩
  · intro nm hnm
    rcases h.no_other nm hnm with hC | hl
    · exact Or.inl hC
    · exact Or.inr (hnames ▸ hl)

/-- A renaming of a lemma's type parameters for one context is one for any context with the same
    rigid type variables and the same variable lookups. -/
theorem LemmaAlphaVariant.congr {C C' : LContext CoreLParams} {Γ Γ' : TContext Unit}
    {l l' : Lemma} (hrigid : C'.rigidTypeVars = C.rigidTypeVars)
    (hscope : TContext.FindEq (T := CoreLParams) Γ' Γ) (h : LemmaAlphaVariant C Γ l l') :
    LemmaAlphaVariant C' Γ' l l' := by
  obtain ⟨ren, hren, rfl⟩ := h
  exact ⟨ren, TyArgRenaming.congr hrigid hscope hren, rfl⟩

/-- Declaration typing by the typechecker spec transfers to a type scope with the same lookups
    and aliases, with an output scope of the same lookups and aliases. -/
private theorem DeclHasType_transport {P : Program}
    {C C' : Expression.TyContext} {Γ Ξ Γ' : TContext Unit} {d : Decl}
    (hR : TContext.FindEq (T := CoreLParams) Ξ Γ)
    (h : DeclHasType P C Γ d C' Γ') :
    ∃ Ξ', DeclHasType P C Ξ d C' Ξ' ∧ TContext.FindEq (T := CoreLParams) Ξ' Γ' := by
  cases h
  case type_con =>
    rename_i tc md hadd
    exact ⟨Ξ, .type_con C C' Ξ tc md hadd, hR⟩
  case type_syn =>
    rename_i ts md hok
    obtain ⟨storedTy, hok⟩ := hok
    obtain ⟨hok', hR'⟩ := InputSynonymOk.of_findEq hR hok
    exact ⟨_, .type_syn C Ξ ts md _ ⟨storedTy, hok'⟩, hR'⟩
  case type_data =>
    rename_i block md block_r hcompat hadd
    exact ⟨Ξ, .type_data C C' Ξ block md block_r
      (MutualBlockTyCompat.of_aliasEquiv (fun _ _ hc => hR.aliases ▸ hc) hcompat) hadd, hR⟩
  case ax =>
    rename_i ax md hscoped hty hannots
    exact ⟨Ξ, .ax C Ξ ax md (HasType_FindEq C _ _ ax.e _ hR hty)
      (writtenAnnotsOk_of_aliases_eq hR.aliases hannots) hscoped, hR⟩
  case lemma =>
    rename_i l l' md hnodup hallowed hscoped hv hty hannots
    exact ⟨Ξ, .lemma C Ξ l l' md (hv.congr rfl hR) (HasType_FindEq C _ _ l'.e _ hR hty)
      (writtenAnnotsOk_of_aliases_eq hR.aliases hannots) hnodup hallowed hscoped, hR⟩
  case distinct =>
    rename_i l es md hscoped hall hannots
    obtain ⟨mty, hall⟩ := hall
    exact ⟨Ξ, .distinct C Ξ l es md
      ⟨mty, fun e he => HasType_FindEq C _ _ e _ hR (hall e he)⟩
      (fun e he => writtenAnnotsOk_of_aliases_eq hR.aliases (hannots e he)) hscoped, hR⟩
  case proc =>
    rename_i proc md hp
    obtain ⟨proc', hv, hproc⟩ := hp
    exact ⟨Ξ, .proc C Ξ proc md ⟨proc', hv.congr rfl hR, ProcHasTypeExact_transport hR hproc⟩, hR⟩
  case func =>
    rename_i func f' md hnr hnew hv hfunc hext
    exact ⟨Ξ, .func C C' Ξ func f' md hnr hnew (hv.congr rfl hR)
      (FuncHasTypeExact_transport hR hfunc)
      (hext.mono fun _ _ => FuncEntryOk.of_aliases_eq hR.aliases), hR⟩
  case recFuncBlock =>
    rename_i Cstub funcs funcs' md stubs fullFuncs hne hnew hnoinline hstubs hfull hrec hvars
      hextStub hall hextFull
    exact ⟨Ξ, .recFuncBlock C Cstub C' Ξ funcs funcs' md stubs fullFuncs hne hnew hnoinline
      (List.Rel₂.imp (fun _ _ hv => FuncAlphaVariant.congr rfl hR hv) hvars) hstubs hfull
      (hextStub.mono fun _ _ => FuncEntryOk.of_aliases_eq hR.aliases)
      (hextFull.mono fun _ _ => FuncEntryOk.of_aliases_eq hR.aliases)
      (fun f hf => FuncHasTypeExact_transport hR (hall f hf)) hrec, hR⟩

/-- `DeclsHasType` transfers to a type scope with the same lookups and aliases, with an output
    scope of the same lookups and aliases. -/
theorem DeclsHasType_transport {P : Program}
    {C C' : Expression.TyContext} {Γ Ξ Γ' : TContext Unit} {ds : List Decl}
    (hR : TContext.FindEq (T := CoreLParams) Ξ Γ)
    (h : DeclsHasType P C Γ ds C' Γ') :
    ∃ Ξ', DeclsHasType P C Ξ ds C' Ξ' ∧ TContext.FindEq (T := CoreLParams) Ξ' Γ' := by
  induction h generalizing Ξ with
  | nil C0 Γ0 => exact ⟨Ξ, .nil _ _, hR⟩
  | cons C0 C1 C2 Γ0 Γ1 Γ2 d ds hd _ IH =>
    obtain ⟨Ξ1, hd', hR1⟩ := DeclHasType_transport hR hd
    obtain ⟨Ξ2, hds', hR2⟩ := IH hR1
    exact ⟨Ξ2, .cons _ _ _ _ _ _ _ _ hd' hds', hR2⟩

/-- A well-typed function stays well typed from variable scopes with the same lookups. -/
theorem FuncWellTyped.of_find? {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {func : Function} (hfind : ∀ y, ts'.find? y = ts.find? y) (h : FuncWellTyped C ts func) :
    FuncWellTyped C ts' func := by
  have hf : ∀ y, (funcScopes ts' func).find? y = (funcScopes ts func).find? y :=
    HMaps.find?_push_congr hfind _
  refine
    { inputsNodup := h.inputsNodup
      typeArgsNodup := h.typeArgsNodup
      noUndeclaredVars := h.noUndeclaredVars
      typeArgsInSignature := h.typeArgsInSignature
      signatureWellKinded := h.signatureWellKinded
      bodyTyped := fun body hb => (h.bodyTyped body hb).of_find? hf
      measureOnlyRecursive := h.measureOnlyRecursive
      measureTyped := ?_
      preconditionsTyped := fun p hp => (h.preconditionsTyped p hp).of_find? hf
      axiomsTyped := fun ax hax => (h.axiomsTyped ax hax).of_find? hf
      annotsScoped := h.annotsScoped
      notConstr := h.notConstr }
  intro m hm
  have hmt := h.measureTyped m hm
  cases m
  case fvar =>
    obtain ⟨ty, hty, hint | ⟨n, args, hc, hdt, ht⟩⟩ := hmt
    · exact ⟨ty, hty, .inl (hint.of_find? hf)⟩
    · exact ⟨ty, hty, .inr ⟨n, args, hc, hdt, ht.of_find? hf⟩⟩
  all_goals exact hmt.of_find? hf

/-- A well-typed procedure body stays well typed from variable scopes with the same lookups. -/
theorem ProcBodyWellTyped.of_find? {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {body : Procedure.Body} (hfind : ∀ y, ts'.find? y = ts.find? y)
    (h : ProcBodyWellTyped P C ts body) : ProcBodyWellTyped P C ts' body := by
  cases h with
  | structured ss C' tsOut o hss =>
    obtain ⟨tsOut', hss', -⟩ := StatementsWellTyped.of_findEq hss hfind
    exact .structured ss C' tsOut' o hss'
  | cfg c R Γ o hg => exact .cfg c R Γ o (hg.of_find? hfind)
  | abstract => exact .abstract

/-- A well-typed procedure stays well typed from variable scopes with the same lookups. -/
theorem ProcWellTyped.of_find? {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {proc : Procedure} (hfind : ∀ y, ts'.find? y = ts.find? y)
    (h : ProcWellTyped P C ts proc) : ProcWellTyped P C ts' proc := by
  have hin : ∀ y, (procInputScopes ts' proc).find? y = (procInputScopes ts proc).find? y :=
    HMaps.find?_push_congr hfind _
  have hbody : ∀ y, (procBodyScopes ts' proc).find? y = (procBodyScopes ts proc).find? y :=
    HMaps.find?_push_congr hfind _
  refine
    { inputsNodup := h.inputsNodup
      outputsNodup := h.outputsNodup
      oldNamesFresh := h.oldNamesFresh
      inoutTypesEqual := h.inoutTypesEqual
      typeArgsNodup := h.typeArgsNodup
      noUndeclaredVars := h.noUndeclaredVars
      annotTyVarsBound := h.annotTyVarsBound
      signatureWellKinded := h.signatureWellKinded
      modRights := h.modRights
      preconditionsTyped := fun c hc => (h.preconditionsTyped c hc).of_find? hin
      postconditionsTyped := fun c hc => (h.postconditionsTyped c hc).of_find? hbody
      bodyTyped := ?_ }
  exact ProcBodyWellTyped.of_find? hbody h.bodyTyped

/-- A well-typed declaration stays well typed from variable scopes with the same lookups. -/
theorem DeclWellTyped.of_find? {P : Program} {C C' : LContext CoreLParams}
    {ts ts' : TypeScopes} {d : Decl} (hfind : ∀ y, ts'.find? y = ts.find? y)
    (h : DeclWellTyped P C ts d C') : DeclWellTyped P C ts' d C' :=
  match h with
  | .type_con _ _ _ _ _ hadd => .type_con _ _ _ _ _ hadd
  | .type_syn _ _ _ _ hwf hnr hty => .type_syn _ _ _ _ hwf hnr hty
  | .type_data _ _ _ _ _ hadd => .type_data _ _ _ _ _ hadd
  | .ax _ _ _ _ hty hsc => .ax _ _ _ _ (hty.of_find? hfind) hsc
  | .lemma _ _ _ _ hty hnd hsc => .lemma _ _ _ _ (hty.of_find? hfind) hnd hsc
  | .distinct _ _ _ _ _ ⟨mty, hty⟩ hsc =>
    .distinct _ _ _ _ _ ⟨mty, fun e he => (hty e he).of_find? hfind⟩ hsc
  | .proc _ _ _ _ hp => .proc _ _ _ _ (hp.of_find? hfind)
  | .func _ _ _ _ _ hnr hfresh hf hext => .func _ _ _ _ _ hnr hfresh (hf.of_find? hfind) hext
  | .recFuncBlock _ _ _ _ _ _ _ _ hne hfresh hinl hstubs hfull hextS hext hfs hrec =>
    .recFuncBlock _ _ _ _ _ _ _ _ hne hfresh hinl hstubs hfull hextS hext
      (fun f hf => (hfs f hf).of_find? hfind) hrec

/-- A well-typed declaration list stays well typed from variable scopes with the same
    lookups. -/
theorem DeclsWellTyped.of_find? {P : Program} {C C' : LContext CoreLParams}
    {ts ts' : TypeScopes} {ds : List Decl} (hfind : ∀ y, ts'.find? y = ts.find? y)
    (h : DeclsWellTyped P C ts ds C') : DeclsWellTyped P C ts' ds C' := by
  induction h with
  | nil => exact .nil _ _
  | cons _ _ _ _ _ _ hd _ ih => exact .cons _ _ _ _ _ _ (hd.of_find? hfind) (ih hfind)

/-! ### Programs whose procedures change only their bodies -/

/-- A declaration ends in a context that extends the one it starts in. -/
private theorem DeclWellTyped.contextExtends {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeScopes} {d : Decl} (h : DeclWellTyped P C ts d C') : ContextExtends C C' := by
  cases h with
  | type_con _ _ _ _ hadd => exact .of_addKnownTypeWithError hadd
  | type_data _ _ _ _ hadd => exact .of_addMutualBlock hadd
  | func _ _ _ _ _ _ _ hext => exact .of_factoryExtendedBy hext
  | recFuncBlock _ _ _ _ _ _ _ _ _ _ _ _ _ hext _ _ => exact .of_factoryExtendedBy hext
  | _ => exact .refl _

/-- The known types after a declaration are those before it and the types it declares. -/
theorem DeclWellTyped.knownTypesAll {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeScopes} {d : Decl} {q : String → Prop} (h : DeclWellTyped P C ts d C')
    (hall : LContext.KnownTypesAll q C)
    (hnames : declNameKind d = .type → ∀ n ∈ d.names, q n.name) :
    LContext.KnownTypesAll q C' := by
  cases h with
  | type_con _ _ tc md hadd =>
    exact KnownTypesAll_addKnownTypeWithError C C' _ _
      (hnames rfl ⟨tc.name, ()⟩ (by simp [Decl.names, TypeDecl.names])) hadd hall
  | type_data _ _ block md hadd =>
    exact KnownTypesAll_addMutualBlock C C' block
      (fun dt hdt => hnames rfl ⟨dt.name, ()⟩ (by
        simp only [Decl.names, TypeDecl.names, List.mem_map]
        exact ⟨dt, hdt, rfl⟩)) hadd hall
  | func _ _ _ _ _ _ _ hext =>
    exact fun n hn => hall n (by rw [hext.knownTypes_eq] at hn; exact hn)
  | recFuncBlock _ _ _ _ _ _ _ _ _ _ _ _ _ hext _ _ =>
    exact fun n hn => hall n (by rw [hext.knownTypes_eq] at hn; exact hn)
  | _ => exact hall

/-- Declarations typed one after the other type their concatenation. -/
theorem DeclsWellTyped.append {P : Program} {C C₁ C₂ : LContext CoreLParams}
    {ts : TypeScopes} : ∀ {a b : List Decl}, DeclsWellTyped P C ts a C₁ →
      DeclsWellTyped P C₁ ts b C₂ → DeclsWellTyped P C ts (a ++ b) C₂
  | [], _, .nil _ _, hb => hb
  | _ :: _, _, .cons _ _ _ _ _ _ hd ha, hb => .cons _ _ _ _ _ _ hd (ha.append hb)

/-- A well-typed procedure body stays well typed against a program giving every procedure it calls
    a signature with every instantiation of the original's, and declaring only type names the
    original program declares. -/
private theorem ProcBodyWellTyped.program_congr_calls {P1 P2 : Program}
    {C : LContext CoreLParams} {ts : TypeScopes} {body : Procedure.Body}
    (hnames : ∀ n ∈ programNamesOfKind P2 .type, n ∈ programNamesOfKind P1 .type)
    (hagree : ProcedureCallsRel ProcSigInstOf P1 P2 (Procedure.Body.calledProcedureNames body))
    (h : ProcBodyWellTyped P1 C ts body) : ProcBodyWellTyped P2 C ts body := by
  cases h with
  | structured ss C' ts' o hss =>
    have hagree' : ProcedureCallsRel ProcSigInstOf P1 P2 (Statements.calledProcedureNames ss) := by
      simpa using hagree
    exact .structured ss C' ts' o
      (StatementsWellTyped.program_congr_calls hnames hagree' hss)
  | cfg c R Γ o hg =>
    refine .cfg c R Γ o (hg.map (fun t b hb x hx _ _ hc => ?_) (fun _ _ he => he)
      (KnownTypesExtends.refl _) (fun _ _ _ h => h))
    refine CmdExtWellTyped.program_congr_calls (fun n hn => hagree n ?_) hc
    simp only [Procedure.Body.calledProcedureNames, List.mem_flatMap]
    exact ⟨(t, b), List.mem_of_lookup_eq_some hb, x, hx, hn⟩
  | abstract => exact .abstract

/-- A well-typed procedure stays well typed against a program giving every procedure it calls a
    signature with every instantiation of the original's, and declaring only type names the
    original program declares. -/
theorem ProcWellTyped.program_congr_calls {P1 P2 : Program} {C : LContext CoreLParams}
    {ts : TypeScopes} {proc : Procedure}
    (hnames : ∀ n ∈ programNamesOfKind P2 .type, n ∈ programNamesOfKind P1 .type)
    (hagree : ProcedureCallsRel ProcSigInstOf P1 P2 (Procedure.calledProcedureNames proc))
    (h : ProcWellTyped P1 C ts proc) : ProcWellTyped P2 C ts proc where
  inputsNodup := h.inputsNodup
  outputsNodup := h.outputsNodup
  oldNamesFresh := h.oldNamesFresh
  inoutTypesEqual := h.inoutTypesEqual
  typeArgsNodup := h.typeArgsNodup
  noUndeclaredVars := h.noUndeclaredVars
  annotTyVarsBound := h.annotTyVarsBound
  signatureWellKinded := h.signatureWellKinded
  modRights := h.modRights
  preconditionsTyped := h.preconditionsTyped
  postconditionsTyped := h.postconditionsTyped
  bodyTyped := by
    have hagree' : ProcedureCallsRel ProcSigInstOf P1 P2
        (Procedure.Body.calledProcedureNames proc.body) := by
      simpa using hagree
    exact ProcBodyWellTyped.program_congr_calls hnames hagree' h.bodyTyped

/-- A procedure with another body is typed when its body is, in the scopes of its formals, and
    the body mentions only type variables that are type parameters and modifies only outputs and
    variables it declares. -/
theorem ProcWellTyped.of_body {P P' : Program} {C : LContext CoreLParams} {ts : TypeScopes}
    {proc : Procedure} {b : Procedure.Body} (h : ProcWellTyped P C ts proc)
    (hannot : ∀ v ∈ bodyCollect annotTyVars LMonoTy.freeVars b, v ∈ proc.header.typeArgs)
    (hmod : ∀ v ∈ HasVarsImp.modifiedVars (P := Expression) b,
      v ∈ proc.header.outputs.keys ++ HasVarsImp.definedVars (P := Expression) b false)
    (hbody : ProcBodyWellTyped P' C (procBodyScopes ts proc) b) :
    ProcWellTyped P' C ts { proc with body := b } where
  inputsNodup := h.inputsNodup
  outputsNodup := h.outputsNodup
  oldNamesFresh := h.oldNamesFresh
  inoutTypesEqual := h.inoutTypesEqual
  typeArgsNodup := h.typeArgsNodup
  noUndeclaredVars := h.noUndeclaredVars
  annotTyVarsBound v hv := by
    simp only [procCollect, List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · exact h.annotTyVarsBound v (by simp only [procCollect, List.mem_append]; exact .inl (.inl hv))
    · exact h.annotTyVarsBound v (by simp only [procCollect, List.mem_append]; exact .inl (.inr hv))
    · exact hannot v hv
  signatureWellKinded := h.signatureWellKinded
  modRights := hmod
  preconditionsTyped := h.preconditionsTyped
  postconditionsTyped := h.postconditionsTyped
  bodyTyped := hbody

/-- The type variables a procedure's body mentions are type parameters of the procedure. -/
theorem ProcWellTyped.bodyCollect_annotTyVars {P : Program} {C : LContext CoreLParams}
    {ts : TypeScopes} {proc : Procedure} (h : ProcWellTyped P C ts proc) :
    ∀ v ∈ bodyCollect annotTyVars LMonoTy.freeVars proc.body, v ∈ proc.header.typeArgs :=
  fun v hv => h.annotTyVarsBound v (by simp only [procCollect, List.mem_append]; exact .inr hv)

/-- A program whose declarations are alike those of `p` gives every procedure of `p` a procedure
    of its name with the same header, so with every instantiation of its signature. -/
theorem procedureCallsRel_of_alike {p p' : Program} (h : Decls.Alike p.decls p'.decls)
    (names : List String) : ProcedureCallsRel ProcSigInstOf p p' names := by
  intro x _ q hq
  obtain ⟨q', b, hq', rfl, -⟩ := Program.Procedure.find?_of_alike h hq
  exact ⟨q', hq', ProcSigInstOf.of_header_eq rfl⟩

/-- Programs with alike declarations declare the same names of each kind. -/
theorem programNamesOfKind_of_alike {p p' : Program} (h : Decls.Alike p.decls p'.decls)
    (k : DeclKind) : programNamesOfKind p' k = programNamesOfKind p k := by
  unfold programNamesOfKind
  have hr := h.rel₂
  generalize p.decls = ds at hr
  generalize p'.decls = ds' at hr
  induction hr with
  | nil => rfl
  | cons hd _ ih =>
    rcases hd with rfl | ⟨proc, md, b, rfl, rfl, -⟩ <;>
      simp only [List.filter_cons] <;> split <;>
      simp_all [declNameKind, Decl.kind, Decl.names, Decl.name]

/-- **A program whose procedures keep their headers is well typed when each procedure is.**
    Let the declarations of `p'` be related to those of `p` position by position by `R`, which
    relates only alike declarations (`Decl.Alike`: the same declaration, or a procedure with
    another body of the same opacity). When `p` is well typed from the context `C0` and every
    procedure of `p` typed in a context extending `C0` gives, in that context, the procedure of
    `p'` it is related to typed in `p'`, then `p'` is well typed from `C0`. -/
theorem ProgramWellTyped.of_rel₂ {R : Decl → Decl → Prop} {C0 : LContext CoreLParams}
    {ts : TypeScopes} {p p' : Program} (h : ProgramWellTyped C0 ts p)
    (hrel : List.Rel₂ R p.decls p'.decls) (halike : ∀ d d', R d d' → Decl.Alike d d')
    (hproc : ∀ (C : LContext CoreLParams) (proc : Procedure) md (b : Procedure.Body),
      R (.proc proc md) (.proc { proc with body := b } md) → ContextExtends C0 C →
      ProcWellTyped p C ts proc → ProcWellTyped p' C ts { proc with body := b }) :
    ProgramWellTyped C0 ts p' := by
  obtain ⟨hnd, C', hds⟩ := h
  have hal : Decls.Alike p.decls p'.decls := Decls.Alike.of_rel₂ halike hrel
  have hdecl : ∀ (C C'' : LContext CoreLParams) d d', R d d' → ContextExtends C0 C →
      DeclWellTyped p C ts d C'' → DeclWellTyped p' C ts d' C'' := by
    intro C C'' d d' hR hext hd
    rcases halike d d' hR with rfl | ⟨proc, md, b, rfl, rfl, -⟩
    · cases hd with
      | proc _ _ _ hp => exact .proc _ _ _ _ (hproc _ _ _ _ hR hext hp)
      | _ => constructor <;> assumption
    · cases hd with
      | proc _ _ _ hp => exact .proc _ _ _ _ (hproc _ proc md b hR hext hp)
  refine ⟨fun k => programNamesOfKind_of_alike hal k ▸ hnd k, C', ?_⟩
  suffices ∀ C ds C'' ds', DeclsWellTyped p C ts ds C'' → List.Rel₂ R ds ds' →
      ContextExtends C0 C → DeclsWellTyped p' C ts ds' C'' from
    this _ _ _ _ hds hrel (.refl _)
  clear hds hrel hnd hal
  intro C ds C'' ds' hd
  induction hd generalizing ds' with
  | nil => intro hr _; cases hr; exact .nil _ _
  | cons _ _ _ _ _ _ hd1 _ ih =>
    intro hr hext
    cases hr with
    | cons hR hr =>
      exact .cons _ _ _ _ _ _ (hdecl _ _ _ _ hR hext hd1)
        (ih hproc hdecl _ hr (hext.trans hd1.contextExtends))

/-- **A program with rewritten structured procedure bodies is well typed when each rewritten
    procedure is.**  Let `p'` have the declarations of `p` with each structured procedure body
    `ss` replaced by a body `ss'` with `R ss ss'` (`Decl.BodyRel R`), and let every declaration
    of `p` satisfy `Q`. When `p` is well typed from the context `C0`, and every procedure of `p`
    satisfying `Q` and typed in `p` in a context extending `C0` is typed in `p'` with its body
    replaced, given that `p'` declares only type names of `p` and gives every procedure of `p` one
    with its signature's instances, then `p'` is well typed from `C0`. -/
theorem ProgramWellTyped.of_bodyRel {R : Statements → Statements → Prop} {Q : Decl → Prop}
    {C0 : LContext CoreLParams} {ts : TypeScopes} {p p' : Program}
    (h : ProgramWellTyped C0 ts p) (hrel : List.Rel₂ (Decl.BodyRel R) p.decls p'.decls)
    (hQ : ∀ d ∈ p.decls, Q d)
    (hbody : ∀ (C : LContext CoreLParams) (proc : Procedure) md (ss ss' : Statements) (opq : Bool),
      Q (.proc proc md) → proc.body = .structured ss opq → R ss ss' → ContextExtends C0 C →
      (∀ n ∈ programNamesOfKind p' .type, n ∈ programNamesOfKind p .type) →
      (∀ names, ProcedureCallsRel ProcSigInstOf p p' names) →
      ProcWellTyped p C ts proc → ProcWellTyped p' C ts { proc with body := .structured ss' opq }) :
    ProgramWellTyped C0 ts p' := by
  have hal : Decls.Alike p.decls p'.decls := Decls.Alike.of_rel₂ (fun _ _ h => h.alike) hrel
  have hnames : ∀ n ∈ programNamesOfKind p' .type, n ∈ programNamesOfKind p .type :=
    fun n hn => programNamesOfKind_of_alike hal .type ▸ hn
  have hcalls := procedureCallsRel_of_alike hal
  refine h.of_rel₂ (hrel.imp_mem (S := fun d d' => Decl.BodyRel R d d' ∧ Q d)
    fun d hd _ h => ⟨h, hQ d hd⟩) (fun _ _ h => h.1.alike) ?_
  intro C proc md b ⟨hR, hq⟩ hext hp
  cases hb : proc.body <;> simp only [Decl.BodyRel, hb] at hR
  · rename_i ss opq
    obtain ⟨ss', hss, he⟩ := hR
    obtain rfl : b = .structured ss' opq := by
      simp only [Decl.proc.injEq, Procedure.mk.injEq] at he
      exact he.1.2.2
    exact hbody C proc md ss ss' opq hq hb hss hext hnames hcalls hp
  all_goals
    simp only [Decl.proc.injEq, and_true] at hR
    rw [hR]
    exact hp.program_congr_calls hnames (hcalls _)

/-- A name a declaration of the program declares is among the names of its kind. -/
theorem mem_programNamesOfKind {p : Program} {d : Decl} (hd : d ∈ p.decls)
    {n : Expression.Ident} (hn : n ∈ d.names) : n ∈ programNamesOfKind p (declNameKind d) := by
  unfold programNamesOfKind
  exact List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hd, by simp⟩, hn⟩

end -- public section

end TypeSpec

end Core
