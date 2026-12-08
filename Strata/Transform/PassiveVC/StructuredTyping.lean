/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Transform.Passive.WellTypedProps
import all Strata.DL.Lambda.LTy
import all Strata.Transform.PassiveVC.StructuredDDR
import all Strata.Transform.PassiveVCBracketContractCorrect
import all Strata.Transform.PassiveVCUniquifyInitsCorrect
import all Strata.Transform.StructuredToUnstructured
import all Strata.Transform.StructuredToUnstructuredCorrect
import all Strata.Transform.StructuredToUnstructuredNondetCorrect
import all Strata.Transform.StructuredToUnstructuredScopes
public import Strata.DL.Imperative.CmdSemanticsProps
public import Strata.Transform.Passive.CoreTyped
public import Strata.Transform.PassiveVC.StructuredDDR
public import Strata.Transform.PassiveVC.Typing
public import Strata.Transform.PassiveVCUniquifyInitsCorrect

/-! # The bracketed lowering of a structured body is well typed

For a procedure with a structured body on which `procObligations` succeeds and whose checking
list meets `StructuredPre`, the bracketed lowering `verifyCFG p g` of the body is well typed
under one typing of its variables, a bare Boolean variable allowed as a branch guard
(`CFGWellTypedN`). The lowering renames labels (`uniquifyLabels`) and declarations
(`uniquifyInits`) and builds blocks (`stmtsToBlocks`); typing is carried through each step.

Key definitions: `CmdOK`, `GuardOK` (a command, a guard typed under one typing), `SrcS`/`SrcL`
(a statement and its typed version), `extS` (a typing extended by the declarations of a list).

Key theorems: `listRelI_typed` (the output of `uniquifyInits` is typed under one typing),
`stmtsToBlocks_parts`, `lower_parts` (what the commands and guards of the lowered blocks are),
`structured_cfgWellTypedN`. -/

/-! ## Commands typed under one typing

Per-command typing under one typing (`CmdOK`), well-typed command lists from it
(`wellTyped_of_cmdOK`), and renamed expressions (`rename_typed`). -/

namespace Core.PassiveVC
open Imperative
public section

/-- A type is ground: a monomorphic scheme of a ground type. -/
abbrev GroundTy (ty : Expression.Ty) : Prop := ∃ τ, ty.toMonoType? = some τ ∧ τ.IsGround

/-- The declaration `init y : T := x` reading an unannotated variable, with the read annotated
    `T`; every other command unchanged. -/
@[expose] def annBare : Command → Command
  | .cmd (.init y (.forAll [] τ) (.det (.fvar m x none)) md) =>
    .cmd (.init y (.forAll [] τ) (.det (.fvar m x (some τ))) md)
  | c => c

/-- `annBare` annotates bare reads only (`CmdAnn`). -/
private theorem annBare_ann (c : Command) : CmdAnn c (annBare c) := by
  unfold annBare
  split
  · exact .inr ⟨_, _, _, _, _, rfl, rfl⟩
  · exact .inl rfl

/-- The nondeterministic assignments of the command write variables of ground types under
    `Γ`. -/
@[expose] def NondetOK (Γ : VarTyping Expression) : Command → Prop
  | .cmd (.init _ ty .nondet _) => GroundTy ty
  | .cmd (.set x .nondet _) => ∃ T, Γ x = some T ∧ GroundTy T
  | _ => True

/-- **A command typed under the typing `Γ`**: its right-hand side and condition are typed, its
    annotations agree with `Γ`, and its nondeterministic writes are ground-typed. -/
@[expose] def CmdOK (Γ : VarTyping Expression) (c : Command) : Prop :=
  CmdExt.rhsTyped Expression.Typed Γ c ∧ CmdExt.condsTyped Expression.Typed c ∧
    Γ.annotates (HasTypedVarsImp.typedReadVars (P := Expression) c) ∧ NondetOK Γ c

/-- A branch guard typed under `Γ`: Boolean, its annotations agreeing with `Γ`. -/
@[expose] def GuardOK (Γ : VarTyping Expression) (g : Expression.Expr) : Prop :=
  Expression.Typed g HasBool.boolTy ∧
    ∀ x τ, (x, some τ) ∈ Lambda.LExpr.freeVars g → Γ x = some (.forAll [] τ)

/-- A typing extended with definitions it already gives is unchanged. -/
private theorem extend_eq_self' {Γ : VarTyping Expression} {defs : List (CoreIdent × Expression.Ty)}
    (h : ∀ xt ∈ defs, Γ xt.1 = some xt.2) : Γ.extend defs = Γ := by
  funext y
  unfold VarTyping.extend
  split
  · rename_i d hd
    have hy : d.1 = y := by simpa using List.find?_some hd
    rw [← hy, h d (List.mem_of_find?_eq_some hd)]
  · rfl

/-- The typed definitions of a command statement are its declaration's name and type. -/
private theorem typedDefs_cmd (c : Command) :
    ∀ xt ∈ Stmt.typedDefinedVars (P := Expression) (Stmt.cmd c),
      ∃ e md, c = .cmd (.init xt.1 xt.2 e md) := by
  intro xt hxt
  cases c with
  | cmd c =>
    cases c <;> simp only [Stmt.typedDefinedVars, HasTypedVarsImp.typedDefinedVars,
      CmdExt.typedDefinedVars, Cmd.typedDefinedVars, List.mem_singleton, List.not_mem_nil] at hxt
    subst hxt
    exact ⟨_, _, rfl⟩
  | call => simp [Stmt.typedDefinedVars, HasTypedVarsImp.typedDefinedVars,
      CmdExt.typedDefinedVars] at hxt

/-- **A list of commands typed under one typing is well typed under it**, when each declaration
    declares its variable at the type the typing gives. -/
private theorem wellTyped_of_cmdOK {Γ : VarTyping Expression} : ∀ (cs : List Command),
    (∀ c ∈ cs, CmdOK Γ c) →
    (∀ c ∈ cs, ∀ x ty e md, c = .cmd (.init x ty e md) → Γ x = some ty) →
    Statements.WellTyped Γ (cs.map Stmt.cmd) := by
  intro cs hok hdec
  suffices H : Block.rhsTyped Expression.Typed Γ (cs.map Stmt.cmd) ∧
      Block.condsTyped Expression.Typed (cs.map Stmt.cmd) ∧
      Block.fvarTypesWellAnnotated Γ (cs.map Stmt.cmd) ∧
      Block.nondetGround GroundTy (fun x => ∃ T, Γ x = some T ∧ GroundTy T) Γ
        (cs.map Stmt.cmd) from ⟨⟨H.1, H.2.1, H.2.2.1⟩, _, H.2.2.2⟩
  induction cs with
  | nil => exact ⟨trivial, trivial, trivial, trivial⟩
  | cons c cs ih =>
    have he : Γ.extend (Stmt.typedDefinedVars (P := Expression) (Stmt.cmd c)) = Γ :=
      extend_eq_self' fun xt hxt => (typedDefs_cmd c xt hxt).elim fun e ⟨md, h⟩ =>
        hdec c List.mem_cons_self _ _ e md h
    obtain ⟨r, k, a, n⟩ := ih (fun c' h => hok c' (List.mem_cons_of_mem _ h))
      (fun c' h => hdec c' (List.mem_cons_of_mem _ h))
    obtain ⟨hr, hk, ha, hn⟩ := hok c List.mem_cons_self
    have hd := hdec c List.mem_cons_self
    refine ⟨⟨hr, by rw [he]; exact r⟩, ⟨hk, k⟩, ⟨ha, by rw [he]; exact a⟩,
      ⟨?_, by rw [he]; exact n⟩⟩
    show CmdExt.nondetGround _ _ _ c
    rcases c with (⟨x, ty, rhs, md⟩ | ⟨x, rhs, md⟩ | _ | _ | _) | _
    · have hx := hd x ty rhs md rfl
      refine ⟨fun _ => ⟨ty, hx, ?_⟩, fun ⟨T, hT, hg⟩ => Option.some.inj (hT.symm.trans hx) ▸ hg⟩
      cases rhs with
      | nondet => exact hn
      | det e => obtain ⟨τ, h1, h2, -⟩ := hr; exact ⟨τ, h1, h2⟩
    · refine ⟨fun _ => ?_, id⟩
      cases rhs with
      | nondet => exact hn
      | det e => obtain ⟨T, hT, τ, h1, h2, -⟩ := hr; exact ⟨T, hT, τ, h1, h2⟩
    all_goals trivial

/-- The annotations of the expression `e` agree with the typing `Γ`. -/
abbrev AnnAgree (Γ : VarTyping Expression) (e : Expression.Expr) : Prop :=
  ∀ x τ, (x, some τ) ∈ Lambda.LExpr.freeVars e → Γ x = some (.forAll [] τ)

/-- `VarTyping.annotates` of the annotated occurrences of an expression is `AnnAgree`. -/
private theorem annotates_iff {Γ : VarTyping Expression} {e : Expression.Expr} :
    Γ.annotates (HasFvars.getTypedFvars (P := Expression) e) ↔ AnnAgree Γ e := by
  simp only [VarTyping.annotates, HasFvars.getTypedFvars, Expression.typedFvars, List.mem_filterMap,
    Option.map_eq_some_iff]
  constructor
  · exact fun h x τ hx => h x _ ⟨(x, some τ), hx, τ, rfl, rfl⟩
  · rintro h x ty ⟨⟨y, τ?⟩, hy, τ, rfl, he⟩
    cases he
    exact h y τ hy

/-- A variable annotated with a ground type is typed at that type. -/
private theorem typed_fvar {m : ExpressionMetadata} {x : Expression.Ident} {τ : Lambda.LMonoTy}
    (hg : τ.IsGround) : Expression.Typed (.fvar m x (some τ)) (.forAll [] τ) :=
  ⟨τ, rfl, hg, fun _ _ h => by
    simp only [Lambda.LExpr.freeVars, List.mem_singleton, Prod.mk.injEq] at h
    exact ⟨τ, h.2, hg⟩, .fvar⟩

/-- A renaming with none in effect is the identity. -/
private theorem Renames.ident_of_isEmpty {R : Renames} (h : R.isEmpty = true)
    (y : Expression.Ident) :
    R[y.name]? = none :=
  Std.HashMap.getElem?_of_isEmpty h

/-- **A renamed typed expression is typed**: under renamings `R` that send each variable `Γs`
    types to a variable `Γ` types at the same type, annotated with that type, an expression typed
    at `T` whose annotations agree with `Γs` is, renamed, typed at `T` with annotations agreeing
    with `Γ`. -/
private theorem rename_typed {Γ Γs : VarTyping Expression} {R : Renames}
    (h1 : ∀ y T, Γs y = some T → Γ (R.ident y) = some T)
    (h2 : ∀ (y : Expression.Ident) p, R[y.name]? = some p → ∀ T, Γs y = some T →
      p.2 = T.toMonoType?)
    {e : Expression.Expr} {T : Expression.Ty} (he : Expression.Typed e T) (ha : AnnAgree Γs e) :
    Expression.Typed (R.expr e) T ∧ AnnAgree Γ (R.expr e) := by
  unfold Renames.expr
  split
  · rename_i hem
    exact ⟨he, fun x τ hx => by
      have h := h1 x _ (ha x τ hx)
      rwa [Renames.ident_of_none (Renames.ident_of_isEmpty hem x)] at h⟩
  · have ⟨_, _, _, hgr, _⟩ := he
    have hlook : ∀ y v, (R.get? y.name).map (fun (p : Expression.Ident × Option Lambda.LMonoTy) =>
        (Lambda.LExpr.fvar passiveVCLoc p.1 p.2 : Expression.Expr)) = some v →
        ∀ τ, Γs y = some (.forAll [] τ) → v = .fvar passiveVCLoc (R.ident y) (some τ) := by
      intro y v hv τ hτ
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hv
      rw [Std.HashMap.get?_eq_getElem?] at hp
      rw [Renames.ident_of_some hp, h2 y p hp _ hτ]
      rfl
    refine ⟨typedLaws.substFn _ he fun q hq v hv => ?_, fun x τ hx => ?_⟩
    · obtain ⟨⟨y, τ?⟩, hy, τ, rfl, rfl⟩ : ∃ a ∈ Lambda.LExpr.freeVars e, ∃ τ, a.2 = some τ ∧
          (a.1, Lambda.LTy.forAll [] τ) = q := by
        simpa [HasFvars.getTypedFvars, Expression.typedFvars, List.mem_filterMap] using hq
      rw [hlook y v hv τ (ha y τ hy)]
      obtain ⟨_, h, hg⟩ := hgr y _ hy
      cases h
      exact typed_fvar hg
    · rcases Lambda.LExpr.mem_freeVars_substFvarsBy hx with ⟨hx, hn⟩ | ⟨y, tyy, r, hy, hr, hx⟩
      · have h := h1 x _ (ha x τ hx)
        rw [Std.HashMap.get?_eq_getElem?, Option.map_eq_none_iff] at hn
        rwa [Renames.ident_of_none hn] at h
      · obtain ⟨τy, hτy, -⟩ := hgr y tyy hy
        subst hτy
        rw [hlook y r hr τy (ha y τy hy)] at hx
        simp only [Lambda.LExpr.freeVars, List.mem_singleton, Prod.mk.injEq] at hx
        obtain ⟨rfl, h⟩ := hx
        cases h
        exact h1 y _ (ha y _ hy)

end
end Core.PassiveVC

/-! ## Typing through `uniquifyInits`

The commands and the deterministic guards of the output of `uniquifyInits` are typed under one
typing (`CmdOK`, `GuardOK`) when the source is well typed in scope (`listRelI_typed`). -/

namespace Core.PassiveVC
open Imperative
public section

mutual
/-- **A source statement and its typed version**: the same statement up to block and `exit`
    labels, each command possibly with a bare read of a declaration annotated (`CmdAnn`). -/
inductive SrcS : Statement → Statement → Prop
  | cmd {c c'} : CmdAnn c c' → SrcS (.cmd c) (.cmd c')
  | block {l l' b b' md} : SrcL b b' → SrcS (.block l b md) (.block l' b' md)
  | ite {g t t' f f' md} : SrcL t t' → SrcL f f' → SrcS (.ite g t f md) (.ite g t' f' md)
  | loop {g m i b b' md} : SrcL b b' → SrcS (.loop g m i b md) (.loop g m i b' md)
  | exit {l l' md} : SrcS (.exit l md) (.exit l' md)
  | typeDecl {t md} : SrcS (.typeDecl t md) (.typeDecl t md)

/-- `SrcS` pointwise. -/
inductive SrcL : Statements → Statements → Prop
  | nil : SrcL [] []
  | cons {s s' ss ss'} : SrcS s s' → SrcL ss ss' → SrcL (s :: ss) (s' :: ss')
end

mutual
/-- The commands of a statement, at any nesting level. -/
@[expose] def stmtCmds {P : PureExpr} {C : Type} : Stmt P C → List C
  | .cmd c => [c]
  | .block _ b _ => blockCmds b
  | .ite _ t f _ => blockCmds t ++ blockCmds f
  | .loop _ _ _ b _ => blockCmds b
  | .exit _ _ => []
  | .typeDecl _ _ => []

/-- The commands of a statement list, at any nesting level. -/
@[expose] def blockCmds {P : PureExpr} {C : Type} : List (Stmt P C) → List C
  | [] => []
  | s :: r => stmtCmds s ++ blockCmds r
end

mutual
/-- The deterministic guards of the conditionals of a statement, at any nesting level. -/
@[expose] def stmtGuards {P : PureExpr} {C : Type} : Stmt P C → List P.Expr
  | .ite (.det g) t f _ => g :: (blockGuards t ++ blockGuards f)
  | .ite .nondet t f _ => blockGuards t ++ blockGuards f
  | .block _ b _ => blockGuards b
  | .loop _ _ _ b _ => blockGuards b
  | .cmd _ => []
  | .exit _ _ => []
  | .typeDecl _ _ => []

/-- The deterministic guards of the conditionals of a statement list, at any nesting level. -/
@[expose] def blockGuards {P : PureExpr} {C : Type} : List (Stmt P C) → List P.Expr
  | [] => []
  | s :: r => stmtGuards s ++ blockGuards r
end

/-- **The invariant of the typing of renamed statements**, between the target typing `Γ`, the
    source typing in scope `Γs`, the renamings `R` and the state `st` of `uniquifyInits`: the
    state is well formed, each variable `Γs` types is renamed to one `Γ` types at the same type,
    a renaming of a variable `Γs` types carries its type, and every renamed name is declared. -/
@[expose] def RInv (Γ Γs : VarTyping Expression) (R : Renames) (st : UState) : Prop :=
  st.WF ∧ (∀ y T, Γs y = some T → Γ (R.ident y) = some T) ∧
    (∀ (y : Expression.Ident) p, R[y.name]? = some p → ∀ T, Γs y = some T →
      p.2 = T.toMonoType?) ∧
    ∀ n p, R[n]? = some p → n ∈ st.1

/-- `RInv` holds in a grown well-formed state. -/
private theorem RInv.grow {Γ Γs : VarTyping Expression} {R : Renames} {st st' : UState}
    (h : RInv Γ Γs R st) (hwf : st'.WF) (hg : ∀ n, n ∈ st.1 → n ∈ st'.1) : RInv Γ Γs R st' :=
  ⟨hwf, h.2.1, h.2.2.1, fun n p hp => hg n (h.2.2.2 n p hp)⟩

/-- A typed declaration is left unchanged by `annBare`. -/
private theorem annBare_typed {x : Expression.Ident} {ty : Expression.Ty} {e : Expression.Expr}
    {md : MetaData Expression} (he : Expression.Typed e ty) :
    annBare (.cmd (.init x ty (.det e) md)) = .cmd (.init x ty (.det e) md) := by
  unfold annBare
  split
  · rename_i h
    simp only [CmdExt.cmd.injEq, Cmd.init.injEq, ExprOrNondet.det.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨_, _, _, ha, _⟩ := he
    obtain ⟨_, h, _⟩ := ha _ none (List.mem_singleton_self _)
    cases h
  · rfl

/-- Renaming a bare read gives the renaming of the annotated read, or leaves both unchanged. -/
private theorem rexpr_bare (R : Renames) (m : ExpressionMetadata) (z : Expression.Ident)
    (τ : Lambda.LMonoTy) :
    R.expr (.fvar m z none) = R.expr (.fvar m z (some τ)) ∨
      (R.expr (.fvar m z none) = .fvar m z none ∧
        R.expr (.fvar m z (some τ)) = .fvar m z (some τ)) := by
  unfold Renames.expr
  split
  · exact .inr ⟨rfl, rfl⟩
  · simp only [Lambda.LExpr.substFvarsBy]
    split
    · exact .inl rfl
    · exact .inr ⟨rfl, rfl⟩

/-- **A renamed declaration is typed**: the image `init x' : ty := e` of a source declaration
    whose typed version reads `e_t` (`e` itself, or a bare read annotated at `ty`) typed in scope
    `Γs`, under renamings meeting `RInv`, with `Γ` typing `x'` at `ty`. -/
private theorem cmdOK_init {Γ Γs : VarTyping Expression} {R : Renames} {N : Expression.Ident → Prop}
    (h1 : ∀ y T, Γs y = some T → Γ (R.ident y) = some T)
    (h2 : ∀ (y : Expression.Ident) p, R[y.name]? = some p → ∀ T, Γs y = some T →
      p.2 = T.toMonoType?)
    {x x' : Expression.Ident} {ty : Expression.Ty} {e e_t : ExprOrNondet Expression}
    {md : MetaData Expression}
    (hrel : e_t = e ∨ ∃ m z τ, ty = .forAll [] τ ∧ e = .det (.fvar m z none) ∧
      e_t = .det (.fvar m z (some τ)))
    (hr : CmdExt.rhsTyped Expression.Typed Γs (.cmd (.init x ty e_t md)))
    (ha : Γs.annotates (HasTypedVarsImp.typedReadVars (P := Expression)
      (CmdExt.cmd (.init x ty e_t md))))
    (hn : CmdExt.nondetGround GroundTy N Γs (.cmd (.init x ty e_t md))) :
    CmdOK Γ (annBare (.cmd (.init x' ty (e.map R.expr) md))) := by
  have hdet : ∀ e0, Expression.Typed e0 ty → AnnAgree Γs e0 →
      CmdOK Γ (annBare (.cmd (.init x' ty (.det (R.expr e0)) md))) := fun e0 ht hag => by
    obtain ⟨ht', ha'⟩ := rename_typed h1 h2 ht hag
    rw [annBare_typed ht']
    exact ⟨ht', trivial, annotates_iff.2 ha', trivial⟩
  rcases hrel with rfl | ⟨m, z, τ, rfl, rfl, rfl⟩
  · cases e_t with
    | nondet =>
      simp only [ExprOrNondet.map, annBare]
      exact ⟨trivial, trivial, fun _ _ h => by
        simp [HasTypedVarsImp.typedReadVars, CmdExt.typedReadVars, Cmd.getTypedVars,
          ExprOrNondet.getTypedVars] at h, hn.2 (hn.1 trivial)⟩
    | det e0 => exact hdet e0 hr (annotates_iff.1 ha)
  · have hc := hdet _ hr (annotates_iff.1 ha)
    simp only [ExprOrNondet.map]
    rcases rexpr_bare R m z τ with h | ⟨h, h'⟩
    · rwa [h]
    · rw [h', annBare_typed hr] at hc
      rw [h]
      exact hc

/-- A typed version of a declaration is the declaration with its right-hand side `e` or, for a
    bare read, the read annotated at the declared type. -/
private theorem cmdAnn_init {x : Expression.Ident} {ty : Expression.Ty}
    {e : ExprOrNondet Expression}
    {md : MetaData Expression} {c_t : Command} (h : CmdAnn (.cmd (.init x ty e md)) c_t) :
    ∃ e_t, c_t = .cmd (.init x ty e_t md) ∧ (e_t = e ∨ ∃ m z τ, ty = .forAll [] τ ∧
      e = .det (.fvar m z none) ∧ e_t = .det (.fvar m z (some τ))) := by
  rcases h with rfl | ⟨y, τ, m, z, md', heq, rfl⟩
  · exact ⟨e, rfl, .inl rfl⟩
  · simp only [CmdExt.cmd.injEq, Cmd.init.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    exact ⟨_, rfl, .inr ⟨m, z, τ, rfl, rfl, rfl⟩⟩

/-- A typed version of a command that is no declaration is the command. -/
private theorem cmdAnn_eq {c c_t : Command} (h : CmdAnn c c_t)
    (hc : ∀ y ty e md, c = .cmd (.init y ty e md) → False) : c_t = c := by
  rcases h with h | ⟨_, _, _, _, _, heq, -⟩
  · exact h
  · exact (hc _ _ _ _ heq).elim

mutual
/-- **The image of a statement under `uniquifyInits` is typed under one typing**: when its typed
    version is well typed in scope `Γs`, the renamings meet `RInv`, and `Γ` types every
    declaration of the image at its type, the commands of the image (each with a bare
    declared read annotated, `annBare`) and its deterministic guards are typed under `Γ`, and
    `RInv` holds after it. -/
private theorem stmtRelI_typed {F : String → Prop} {Γ Γs : VarTyping Expression}
    {N : Expression.Ident → Prop} {R R₁ : Renames} {st st₁ : UState} {s s' s_t : Statement}
    (h : StmtRelI F R st s s' R₁ st₁) (hs : SrcS s s_t)
    (hwt : Stmt.rhsTyped Expression.Typed Γs s_t ∧ Stmt.condsTyped Expression.Typed s_t ∧
      Stmt.fvarTypesWellAnnotated Γs s_t ∧ Stmt.nondetGround GroundTy N Γs s_t)
    (hinv : RInv Γ Γs R st)
    (hdec : ∀ x T, (x, T) ∈ Stmt.declaredTypes (P := Expression) s' → Γ x = some T) :
    (∀ c ∈ stmtCmds s', CmdOK Γ (annBare c)) ∧ (∀ g ∈ stmtGuards s', GuardOK Γ g) ∧
      RInv Γ (Γs.extend (Stmt.typedDefinedVars (P := Expression) s_t)) R₁ st₁ := by
  obtain ⟨hwf₁, hg₁, -, -, -⟩ := StmtRelI.inits h hinv.1
  obtain ⟨hwf, h1, h2, h3⟩ := hinv
  cases h with
  | initRen hc hk hF =>
    cases hs with
    | cmd hann =>
    obtain ⟨e_t, rfl, hrel⟩ := cmdAnn_init hann
    rename_i x ty e md k nx
    have hx' := hdec ⟨freshInitName x.name k, x.metadata⟩ ty (by
      simp [Stmt.declaredTypes, HasTypedVarsImp.typedDefinedVars, CmdExt.typedDefinedVars,
        Cmd.typedDefinedVars])
    refine ⟨fun c hc => ?_, nofun, hwf₁, fun y T hy => ?_, fun y p hp T hT => ?_,
      fun n p hp => ?_⟩
    · rcases List.mem_singleton.1 hc with rfl
      exact cmdOK_init h1 h2 hrel hwt.1 hwt.2.2.1 hwt.2.2.2
    · change Γs.extend [(x, ty)] y = some T at hy
      rw [VarTyping.extend_singleton] at hy
      dsimp only at hy
      rw [Renames.ident_insert]
      split at hy
      · rename_i hyx
        subst hyx
        cases hy
        simpa using hx'
      · rename_i hyx
        rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hyx (ident_ext h))]
        exact h1 y T hy
    · change Γs.extend [(x, ty)] y = some T at hT
      rw [VarTyping.extend_singleton] at hT
      dsimp only at hT
      simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at hp
      split at hp
      · rename_i hn
        have hyx : y = x := ident_ext hn.symm
        subst hyx
        simp only [↓reduceIte, Option.some.injEq] at hT hp
        subst hT hp
        rfl
      · rename_i hn
        have hyx : y ≠ x := fun h => hn (by rw [h])
        rw [ite_eq_right_of_eq_false _ _ (eq_false hyx)] at hT
        exact h2 y p hp T hT
    · simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at hp
      split at hp
      · rename_i hn
        subst hn
        exact hg₁ _ (Std.HashSet.mem_iff_contains.2 hc)
      · exact hg₁ n (h3 n p hp)
  | initKeep hc =>
    cases hs with
    | cmd hann =>
    obtain ⟨e_t, rfl, hrel⟩ := cmdAnn_init hann
    rename_i x ty e md
    have hx' := hdec x ty (by
      simp [Stmt.declaredTypes, HasTypedVarsImp.typedDefinedVars, CmdExt.typedDefinedVars,
        Cmd.typedDefinedVars])
    have hRx : R[x.name]? = none := Option.eq_none_iff_forall_ne_some.2 fun p hp => by
      have h := Std.HashSet.mem_iff_contains.1 (h3 _ p hp)
      rw [hc] at h
      cases h
    refine ⟨fun c hc => ?_, nofun, hwf₁, fun y T hy => ?_, fun y p hp T hT => ?_,
      fun n p hp => hg₁ n (h3 n p hp)⟩
    · rcases List.mem_singleton.1 hc with rfl
      exact cmdOK_init h1 h2 hrel hwt.1 hwt.2.2.1 hwt.2.2.2
    · change Γs.extend [(x, ty)] y = some T at hy
      rw [VarTyping.extend_singleton] at hy
      dsimp only at hy
      split at hy
      · rename_i hyx
        subst hyx
        cases hy
        rw [Renames.ident_of_none hRx]
        exact hx'
      · exact h1 y T hy
    · change Γs.extend [(x, ty)] y = some T at hT
      rw [VarTyping.extend_singleton] at hT
      dsimp only at hT
      split at hT
      · rename_i hyx
        subst hyx
        rw [hRx] at hp
        cases hp
      · exact h2 y p hp T hT
  | set =>
    cases hs with
    | cmd hann =>
    obtain rfl := cmdAnn_eq hann fun _ _ _ _ h => by simp at h
    refine ⟨fun c hc => ?_, nofun, hwf₁, h1, h2, h3⟩
    rcases List.mem_singleton.1 hc with rfl
    obtain ⟨T, hT, he⟩ := hwt.1
    obtain ⟨he', ha'⟩ := rename_typed h1 h2 he (annotates_iff.1 hwt.2.2.1)
    exact ⟨⟨T, h1 _ T hT, he'⟩, trivial, annotates_iff.2 ha', trivial⟩
  | havoc =>
    cases hs with
    | cmd hann =>
    obtain rfl := cmdAnn_eq hann fun _ _ _ _ h => by simp at h
    refine ⟨fun c hc => ?_, nofun, hwf₁, h1, h2, h3⟩
    rcases List.mem_singleton.1 hc with rfl
    obtain ⟨T, hT, hg⟩ := hwt.2.2.2.2 (hwt.2.2.2.1 trivial)
    exact ⟨trivial, trivial, fun _ _ h => by
      simp [annBare, HasTypedVarsImp.typedReadVars, CmdExt.typedReadVars, Cmd.getTypedVars,
        ExprOrNondet.getTypedVars] at h, T, h1 _ T hT, hg⟩
  | assert | assume | cover =>
    cases hs with
    | cmd hann =>
    obtain rfl := cmdAnn_eq hann fun _ _ _ _ h => by simp at h
    refine ⟨fun c hc => ?_, nofun, hwf₁, h1, h2, h3⟩
    rcases List.mem_singleton.1 hc with rfl
    obtain ⟨he', ha'⟩ := rename_typed h1 h2 hwt.2.1 (annotates_iff.1 hwt.2.2.1)
    exact ⟨trivial, he', annotates_iff.2 ha', trivial⟩
  | exit =>
    cases hs
    exact ⟨nofun, nofun, hwf₁, h1, h2, h3⟩
  | typeDecl =>
    cases hs
    exact ⟨nofun, nofun, hwf₁, h1, h2, h3⟩
  | block hb =>
    cases hs with
    | block hbs =>
    obtain ⟨hc, hg⟩ := listRelI_typed hb hbs hwt ⟨hwf, h1, h2, h3⟩ hdec
    exact ⟨hc, hg, hwf₁, h1, h2, fun n p hp => hg₁ n (h3 n p hp)⟩
  | ite ht hf =>
    cases hs with
    | ite hts hfs =>
    rename_i c _ _ _ _ _ _ _
    obtain ⟨⟨hgt, rt, rf⟩, ⟨kt, kf⟩, ⟨ag, at_, af⟩, ⟨nt, nf⟩⟩ := hwt
    obtain ⟨tw, tg, -, -, -⟩ := ListRelI.inits ht hwf
    have hdt := fun x T (hx : (x, T) ∈ Block.declaredTypes (P := Expression) _) =>
      hdec x T (List.mem_append_left _ hx)
    have hdf := fun x T (hx : (x, T) ∈ Block.declaredTypes (P := Expression) _) =>
      hdec x T (List.mem_append_right _ hx)
    obtain ⟨ct, gt⟩ := listRelI_typed ht hts ⟨rt, kt, at_, nt⟩ ⟨hwf, h1, h2, h3⟩ hdt
    obtain ⟨cf, gf⟩ := listRelI_typed hf hfs ⟨rf, kf, af, nf⟩
      (RInv.grow ⟨hwf, h1, h2, h3⟩ tw tg) hdf
    refine ⟨fun c hc => (List.mem_append.1 hc).elim (ct c) (cf c), fun g hg => ?_, hwf₁, h1, h2,
      fun n p hp => hg₁ n (h3 n p hp)⟩
    have hgs : ∀ g ∈ blockGuards _ ++ blockGuards _, GuardOK Γ g := fun g hg =>
      (List.mem_append.1 hg).elim (gt g) (gf g)
    cases c with
    | nondet => exact hgs g hg
    | det e =>
      rcases List.mem_cons.1 hg with rfl | hg
      · obtain ⟨he', ha'⟩ := rename_typed h1 h2 hgt (annotates_iff.1 ag)
        exact ⟨he', ha'⟩
      · exact hgs g hg

/-- **The image of a statement list under `uniquifyInits` is typed under one typing**
    (`stmtRelI_typed`, statement by statement). -/
theorem listRelI_typed {F : String → Prop} {Γ Γs : VarTyping Expression}
    {N : Expression.Ident → Prop} {R R' : Renames} {st st' : UState} {ss ss' ss_t : Statements}
    (h : ListRelI F R st ss ss' R' st') (hs : SrcL ss ss_t)
    (hwt : Block.rhsTyped Expression.Typed Γs ss_t ∧ Block.condsTyped Expression.Typed ss_t ∧
      Block.fvarTypesWellAnnotated Γs ss_t ∧ Block.nondetGround GroundTy N Γs ss_t)
    (hinv : RInv Γ Γs R st)
    (hdec : ∀ x T, (x, T) ∈ Block.declaredTypes (P := Expression) ss' → Γ x = some T) :
    (∀ c ∈ blockCmds ss', CmdOK Γ (annBare c)) ∧ (∀ g ∈ blockGuards ss', GuardOK Γ g) := by
  cases h with
  | nil => exact ⟨nofun, nofun⟩
  | cons h1 hr =>
    cases hs with
    | cons hs1 hsr =>
    obtain ⟨⟨r1, r2⟩, ⟨k1, k2⟩, ⟨a1, a2⟩, ⟨n1, n2⟩⟩ := hwt
    obtain ⟨c1, g1, hinv1⟩ := stmtRelI_typed h1 hs1 ⟨r1, k1, a1, n1⟩ hinv
      fun x T hx => hdec x T (List.mem_append_left _ hx)
    obtain ⟨c2, g2⟩ := listRelI_typed hr hsr ⟨r2, k2, a2, n2⟩ hinv1
      fun x T hx => hdec x T (List.mem_append_right _ hx)
    exact ⟨fun c hc => (List.mem_append.1 hc).elim (c1 c) (c2 c),
      fun g hg => (List.mem_append.1 hg).elim (g1 g) (g2 g)⟩
end

mutual
/-- Every statement is a typed version of itself. -/
private theorem SrcS.refl : ∀ s : Statement, SrcS s s
  | .cmd _ => .cmd (.inl rfl)
  | .block _ b _ => .block (SrcL.refl b)
  | .ite _ t f _ => .ite (SrcL.refl t) (SrcL.refl f)
  | .loop _ _ _ b _ => .loop (SrcL.refl b)
  | .exit _ _ => .exit
  | .typeDecl _ _ => .typeDecl

/-- Every statement list is a typed version of itself. -/
private theorem SrcL.refl : ∀ ss : Statements, SrcL ss ss
  | [] => .nil
  | s :: ss => .cons (SrcS.refl s) (SrcL.refl ss)
end

/-- Typing the snapshot reads of the top-level commands gives a typed version. -/
private theorem srcL_typeOldSnapshots : ∀ ss : Statements, SrcL ss (typeOldSnapshots ss)
  | [] => .nil
  | s :: ss => by
    refine .cons ?_ (srcL_typeOldSnapshots ss)
    cases s with
    | cmd c => exact .cmd (typeOldSnapshot_ann c)
    | _ => exact SrcS.refl _

/-- **`uniquifyLabels` keeps typed versions**: a typed version of a list is one of its image
    under `uniquifyLabels`. -/
private theorem srcL_uniquifyLabels (env : List (String × String)) (ss : Statements)
    (st : Std.HashSet String × Std.HashMap String Nat) {X : Statements} (h : SrcL ss X) :
    SrcL ((uniquifyLabels env ss).run st).1 X := by
  revert env st X
  induction [], ss using uniquifyLabels.induct with
  | case1 =>
    intro env st X h
    cases h
    simp only [uniquifyLabels, StateT.run_pure]
    exact .nil
  | case2 _ rest l b md ihR _ ihB =>
    intro env st X h
    rcases h with _ | ⟨hs, hr⟩
    cases hs
    rename_i hb
    obtain ⟨l', st1, heq⟩ : ∃ l' st1, (uniquifyLabels env (.block l b md :: rest)).run st =
        (.block l' ((uniquifyLabels ((l, l') :: env) b).run st1).1 md ::
          ((uniquifyLabels env rest).run ((uniquifyLabels ((l, l') :: env) b).run st1).2).1,
         ((uniquifyLabels env rest).run ((uniquifyLabels ((l, l') :: env) b).run st1).2).2) := by
      rw [uniquifyLabels]
      simp only [StateT.run, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind]
      split
      split
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
    rw [heq]
    exact .cons (.block (ihB _ st1 hb)) (ihR env _ hr)
  | case3 _ rest l md ihR =>
    intro env st X h
    rcases h with _ | ⟨⟨⟩, hr⟩
    obtain ⟨st1, heq⟩ : ∃ st1, (uniquifyLabels env (.exit l md :: rest)).run st =
        (.exit ((env.lookup l).getD l) md :: ((uniquifyLabels env rest).run st1).1,
         ((uniquifyLabels env rest).run st1).2) := by
      rw [uniquifyLabels]; exact ⟨_, rfl⟩
    rw [heq]
    exact .cons .exit (ihR env st1 hr)
  | case4 _ rest c t f md ihR ihT ihF =>
    intro env st X h
    rcases h with _ | ⟨hs, hr⟩
    cases hs
    rename_i ht hf
    obtain ⟨st1, st2, st3, heq⟩ : ∃ st1 st2 st3,
        (uniquifyLabels env (.ite c t f md :: rest)).run st =
        (.ite c ((uniquifyLabels env t).run st1).1 ((uniquifyLabels env f).run st2).1 md ::
          ((uniquifyLabels env rest).run st3).1, ((uniquifyLabels env rest).run st3).2) :=
      by rw [uniquifyLabels]; exact ⟨_, _, _, rfl⟩
    rw [heq]
    exact .cons (.ite (ihT env st1 ht) (ihF env st2 hf)) (ihR env st3 hr)
  | case5 _ rest g m i b md ihR ihB =>
    intro env st X h
    rcases h with _ | ⟨hs, hr⟩
    cases hs
    rename_i hb
    obtain ⟨st1, st2, heq⟩ : ∃ st1 st2,
        (uniquifyLabels env (.loop g m i b md :: rest)).run st =
        (.loop g m i ((uniquifyLabels env b).run st1).1 md ::
          ((uniquifyLabels env rest).run st2).1, ((uniquifyLabels env rest).run st2).2) :=
      by rw [uniquifyLabels]; exact ⟨_, _, rfl⟩
    rw [heq]
    exact .cons (.loop (ihB env st1 hb)) (ihR env st2 hr)
  | case6 _ rest s h1 h2 h3 h4 ihR =>
    intro env st X h
    rcases h with _ | ⟨hs, hr⟩
    obtain ⟨st1, heq⟩ : ∃ st1, (uniquifyLabels env (s :: rest)).run st =
        (s :: ((uniquifyLabels env rest).run st1).1, ((uniquifyLabels env rest).run st1).2) := by
      cases s with
      | block => exact (h1 _ _ _ rfl).elim
      | exit => exact (h2 _ _ rfl).elim
      | ite => exact (h3 _ _ _ _ rfl).elim
      | loop => exact (h4 _ _ _ _ _ rfl).elim
      | cmd | typeDecl => rw [uniquifyLabels] <;> first | exact ⟨_, rfl⟩ | nofun
    rw [heq]
    exact .cons hs (ihR env st1 hr)

end
end Core.PassiveVC

/-! ## The parts of the lowered blocks

Every command of a block of `stmtsToBlocks` is a pending command, a command of the list, or the
declaration of a fresh guard of a nondeterministic conditional, and every branch guard is `true`,
a deterministic guard of the list, or such a fresh guard (`stmtsToBlocks_parts`). -/

namespace StructuredToUnstructuredCorrect.S2UTrace
open Imperative Imperative.StructuredToUnstructured Core.PassiveVC

public section

/-- The declaration of the guard of a nondeterministic conditional `stmtsToBlocks` generates. -/
@[expose] def IsGuardInit (c : Cmd Core.Expression) : Prop :=
  ∃ g md, c = HasInit.init (HasIdent.ident (P := Core.Expression)
    (StringGenState.gen nondetItePrefix g).1) HasBool.boolTy .nondet md

/-- The guard of a nondeterministic conditional `stmtsToBlocks` generates. -/
@[expose] def IsGuardVar (e : Core.Expression.Expr) : Prop :=
  ∃ g, e = HasFvar.mkFvar (HasIdent.ident (P := Core.Expression)
    (StringGenState.gen nondetItePrefix g).1)

/-- The blocks a flush emits hold the pending commands, reversed, and go to the given transfer,
    or to `k` when none is given. -/
private theorem flush_parts (pfx : String) (accum : List (Cmd Core.Expression))
    (tr? : Option (DetTransferCmd String Core.Expression)) (k : String)
    (gen gen' : StringGenState) (entry : String)
    (blocks : DetBlocks String (Cmd Core.Expression) Core.Expression)
    (h : flushCmds pfx accum tr? k gen = ((entry, blocks), gen')) :
    ∀ lb ∈ blocks, lb.2.cmds = accum.reverse ∧
      (lb.2.transfer = .goto k ∨ some lb.2.transfer = tr?) := by
  unfold flushCmds at h
  split at h
  · split at h
    · simp only [pure, StateT.pure] at h
      obtain ⟨⟨-, rfl⟩, -⟩ := h
      nofun
    · simp only [bind, StateT.bind, pure, StateT.pure] at h
      obtain ⟨⟨-, rfl⟩, -⟩ := h
      intro lb hlb
      rcases List.mem_singleton.1 hlb with rfl
      exact ⟨rfl, .inl rfl⟩
  · simp only [bind, StateT.bind, pure, StateT.pure] at h
    obtain ⟨⟨-, rfl⟩, -⟩ := h
    intro lb hlb
    rcases List.mem_singleton.1 hlb with rfl
    exact ⟨rfl, .inr rfl⟩

/-- **The parts of the blocks of a lowered list**: for a loop-free list `ss` with the pending
    commands `accum`, every command of a block `stmtsToBlocks` emits is pending, a command of
    `ss`, or the declaration of a generated guard (`IsGuardInit`), and every branch guard is
    `true`, a deterministic guard of `ss`, or a generated guard (`IsGuardVar`). -/
theorem stmtsToBlocks_parts (k : String) (ss : List (Stmt Core.Expression (Cmd Core.Expression)))
    (exitConts : List (Option String × String)) (accum : List (Cmd Core.Expression))
    (gen gen' : StringGenState) (entry : String)
    (blocks : DetBlocks String (Cmd Core.Expression) Core.Expression)
    (h : stmtsToBlocks k ss exitConts accum gen = ((entry, blocks), gen'))
    (hnl : Block.noLoops ss = true) :
    ∀ lb ∈ blocks, (∀ c ∈ lb.2.cmds, c ∈ accum ∨ c ∈ blockCmds ss ∨ IsGuardInit c) ∧
      ∀ g lt lf md, lb.2.transfer = .condGoto g lt lf md →
        g = HasBool.tt ∨ g ∈ blockGuards ss ∨ IsGuardVar g := by
  have hflush : ∀ pfx (acc : List (Cmd Core.Expression)) tr? k' gen0 gen1 e0
      (B : DetBlocks String (Cmd Core.Expression) Core.Expression),
      flushCmds pfx acc tr? k' gen0 = ((e0, B), gen1) →
      ∀ lb ∈ B, (∀ c ∈ lb.2.cmds, c ∈ acc) ∧ ∀ g lt lf md,
        lb.2.transfer = .condGoto g lt lf md →
          g = HasBool.tt ∨ some (DetTransferCmd.condGoto g lt lf md) = tr? :=
    fun pfx acc tr? k' gen0 gen1 e0 B hf lb hlb => by
      obtain ⟨hc, ht⟩ := flush_parts pfx acc tr? k' gen0 gen1 e0 B hf lb hlb
      refine ⟨fun c h => List.mem_reverse.1 (hc ▸ h), fun g lt lf md hg => ?_⟩
      rcases ht with ht | ht
      · rw [ht, DetTransferCmd.goto_eq_condGoto, DetTransferCmd.condGoto.injEq] at hg
        exact .inl hg.1.symm
      · exact .inr (hg ▸ ht)
  have lift : ∀ (S : List (Stmt Core.Expression (Cmd Core.Expression)))
      (acc : List (Cmd Core.Expression))
      (B : DetBlocks String (Cmd Core.Expression) Core.Expression)
      (L : List (Cmd Core.Expression)) (G : List Core.Expression.Expr),
      (∀ lb ∈ B, (∀ c ∈ lb.2.cmds, c ∈ ([] : List (Cmd Core.Expression)) ∨ c ∈ L ∨
        IsGuardInit c) ∧ ∀ g lt lf md, lb.2.transfer = .condGoto g lt lf md →
          g = HasBool.tt ∨ g ∈ G ∨ IsGuardVar g) →
      (∀ c ∈ L, c ∈ blockCmds S) → (∀ g ∈ G, g ∈ blockGuards S) →
      ∀ lb ∈ B, (∀ c ∈ lb.2.cmds, c ∈ acc ∨ c ∈ blockCmds S ∨ IsGuardInit c) ∧
        ∀ g lt lf md, lb.2.transfer = .condGoto g lt lf md →
          g = HasBool.tt ∨ g ∈ blockGuards S ∨ IsGuardVar g :=
    fun S acc B L G hB hL hG lb hlb => ⟨fun c hc => ((hB lb hlb).1 c hc).elim nofun
      fun h => .inr (h.imp_left (hL c)),
      fun g lt lf md ht => ((hB lb hlb).2 g lt lf md ht).imp_right (Or.imp_left (hG g))⟩
  induction k, ss, exitConts, accum using stmtsToBlocks.induct
    generalizing gen gen' entry blocks with
  | case1 =>
    unfold stmtsToBlocks at h
    intro lb hlb
    obtain ⟨hc, hg⟩ := hflush _ _ _ _ _ _ _ _ h lb hlb
    exact ⟨fun c h => .inl (hc c h), fun g lt lf md ht => (hg g lt lf md ht).imp_right nofun⟩
  | case2 k exitConts accum c rest ih =>
    unfold stmtsToBlocks at h
    intro lb hlb
    obtain ⟨hc, hg⟩ := ih gen gen' entry blocks h
      (by rw [Block.noLoops_cons, Bool.and_eq_true] at hnl; exact hnl.2) lb hlb
    refine ⟨fun c' h => ?_, fun g lt lf md ht => ?_⟩
    · rcases hc c' h with h | h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr (.inl (List.mem_append_left _ List.mem_cons_self))
        · exact .inl h
      · exact .inr (.inl (List.mem_append_right _ h))
      · exact .inr (.inr h)
    · exact (hg g lt lf md ht).imp_right (Or.imp_left fun h => List.mem_append_right _ h)
  | case3 k exitConts accum _ _ rest ih =>
    unfold stmtsToBlocks at h
    intro lb hlb
    obtain ⟨hc, hg⟩ := ih gen gen' entry blocks h
      (by rw [Block.noLoops_cons, Bool.and_eq_true] at hnl; exact hnl.2) lb hlb
    exact ⟨fun c' h => (hc c' h).imp_right (Or.imp_left fun h => List.mem_append_right _ h),
      fun g lt lf md ht => (hg g lt lf md ht).imp_right
        (Or.imp_left fun h => List.mem_append_right _ h)⟩
  | case7 =>
    unfold stmtsToBlocks at h
    intro lb hlb
    obtain ⟨hc, hg⟩ := hflush _ _ _ _ _ _ _ _ h lb hlb
    exact ⟨fun c h => .inl (hc c h), fun g lt lf md ht => (hg g lt lf md ht).imp_right nofun⟩
  | case4 k exitConts accum l b md rest ihR ihB =>
    obtain ⟨next, restBlocks, genRest, bodyEntry, bodyBlocks, genBody, accumEntry, accumBlocks,
      genFlush, hr, hb, hf, -, -, hshape⟩ :=
      blockDecompose' k gen gen' entry blocks accum l b md exitConts rest h
    rw [Block.noLoops_cons, Bool.and_eq_true, Stmt.noLoops_block] at hnl
    have L := lift (.block l b md :: rest) accum
    have Pr := L _ _ _ (ihR gen genRest next restBlocks hr
      hnl.2) (fun c h => List.mem_append_right _ h) (fun g h => List.mem_append_right _ h)
    have Pb := L _ _ _ (ihB next genRest genBody bodyEntry bodyBlocks hb
      hnl.1) (fun c h => List.mem_append_left _ h) (fun g h => List.mem_append_left _ h)
    have Pa := hflush _ _ _ _ _ _ _ _ hf
    intro lb hlb
    have hlb' : lb ∈ accumBlocks ∨ lb = (l, { cmds := [], transfer := .goto bodyEntry }) ∨
        lb ∈ bodyBlocks ∨ lb ∈ restBlocks := by
      rcases hshape with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
        simp only [List.mem_append, List.mem_singleton] at hlb
      · rcases hlb with (h | h) | h
        · exact .inl h
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))
      · rcases hlb with ((h | h) | h) | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))
    rcases hlb' with h | rfl | h | h
    · obtain ⟨hc, hg⟩ := Pa lb h
      exact ⟨fun c h => .inl (hc c h), fun g lt lf md ht => (hg g lt lf md ht).imp_right nofun⟩
    · refine ⟨nofun, fun g lt lf md ht => .inl ?_⟩
      simp only [DetTransferCmd.goto_eq_condGoto, DetTransferCmd.condGoto.injEq] at ht
      exact ht.1.symm
    · exact Pb lb h
    · exact Pr lb h
  | case5 k exitConts accum c t f md rest ihR ihT ihF =>
    cases c with
    | det c =>
      obtain ⟨next, current, thenEntry, elseEntry, restBlocks, thenBlocks, elseBlocks, accumBlocks,
        genRest, genCurrent, genThen, genElse, genFlush, accumEntry, hr, -, ht, hf, hfl, -, -,
        rfl⟩ := iteDecompose k gen gen' entry blocks accum c t f md exitConts rest h
      rw [Block.noLoops_cons, Bool.and_eq_true, Stmt.noLoops_ite, Bool.and_eq_true] at hnl
      have L := lift (.ite (.det c) t f md :: rest) accum
      have Pr := L _ _ _ (ihR gen genRest next restBlocks hr
        hnl.2) (fun c h => List.mem_append_right _ h) (fun g h => List.mem_append_right _ h)
      have Pt := L _ _ _ (ihT next genCurrent genThen thenEntry
        thenBlocks ht hnl.1.1) (fun c h => List.mem_append_left _ (List.mem_append_left _ h))
        (fun g h => List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
      have Pf := L _ _ _ (ihF next genThen genElse elseEntry
        elseBlocks hf hnl.1.2) (fun c h => List.mem_append_left _ (List.mem_append_right _ h))
        (fun g h => List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
      have Pa := hflush _ _ _ _ _ _ _ _ hfl
      intro lb hlb
      simp only [List.mem_append] at hlb
      rcases hlb with ((h | h) | h) | h
      · obtain ⟨hc, hg⟩ := Pa lb h
        refine ⟨fun c h => .inl (hc c h), fun g lt lf md ht => (hg g lt lf md ht).imp_right ?_⟩
        intro he
        simp only [Option.some.injEq, DetTransferCmd.condGoto.injEq] at he
        exact .inl (List.mem_append_left _ (he.1 ▸ List.mem_cons_self))
      · exact Pt lb h
      · exact Pf lb h
      · exact Pr lb h
    | nondet =>
      obtain ⟨next, current, thenEntry, elseEntry, restBlocks, thenBlocks, elseBlocks, accumBlocks,
        genRest, genCurrent, genThen, genElse, hr, -, ht, hf, hfl, rfl⟩ :=
        iteNondetDecompose k gen gen' entry blocks accum t f md exitConts rest h
      rw [Block.noLoops_cons, Bool.and_eq_true, Stmt.noLoops_ite, Bool.and_eq_true] at hnl
      have L := lift (.ite .nondet t f md :: rest) accum
      have Pr := L _ _ _ (ihR gen genRest next restBlocks hr
        hnl.2) (fun c h => List.mem_append_right _ h) (fun g h => List.mem_append_right _ h)
      have Pt := L _ _ _ (ihT next genCurrent genThen thenEntry
        thenBlocks ht hnl.1.1) (fun c h => List.mem_append_left _ (List.mem_append_left _ h))
        (fun g h => List.mem_append_left _ (List.mem_append_left _ h))
      have Pf := L _ _ _ (ihF next genThen genElse elseEntry
        elseBlocks hf hnl.1.2) (fun c h => List.mem_append_left _ (List.mem_append_right _ h))
        (fun g h => List.mem_append_left _ (List.mem_append_right _ h))
      have Pa := hflush _ _ _ _ _ _ _ _ hfl
      intro lb hlb
      simp only [List.mem_append] at hlb
      rcases hlb with ((h | h) | h) | h
      · obtain ⟨hc, hg⟩ := Pa lb h
        refine ⟨fun c h => ?_, fun g lt lf md ht => (hg g lt lf md ht).imp_right ?_⟩
        · rcases List.mem_append.1 (hc c h) with h | h
          · exact .inl h
          · rcases List.mem_singleton.1 h with rfl
            exact .inr (.inr ⟨_, _, rfl⟩)
        · intro he
          simp only [Option.some.injEq, DetTransferCmd.condGoto.injEq] at he
          exact .inr ⟨_, he.1⟩
      · exact Pt lb h
      · exact Pf lb h
      · exact Pr lb h
  | case6 =>
    rw [Block.noLoops_cons, Stmt.noLoops_loop] at hnl
    cases hnl

mutual
/-- The commands of an embedded statement are the embedded commands. -/
private theorem stmtCmds_embed {P : PureExpr} : ∀ s : Stmt P (Cmd P),
    stmtCmds (embedStmt s) = (stmtCmds s).map embedCommand
  | .cmd _ => rfl
  | .block _ b _ => by simp only [embedStmt, stmtCmds]; exact blockCmds_embed b
  | .ite _ t f _ => by simp only [embedStmt, stmtCmds, List.map_append, blockCmds_embed]
  | .loop _ _ _ b _ => by simp only [embedStmt, stmtCmds]; exact blockCmds_embed b
  | .exit _ _ => rfl
  | .typeDecl _ _ => rfl

/-- The commands of an embedded list are the embedded commands. -/
private theorem blockCmds_embed {P : PureExpr} : ∀ ss : List (Stmt P (Cmd P)),
    blockCmds (embedStmts ss) = (blockCmds ss).map embedCommand
  | [] => rfl
  | s :: ss => by
    simp only [embedStmts, blockCmds, List.map_append, stmtCmds_embed, blockCmds_embed]
end

mutual
/-- The guards of an embedded statement are its guards. -/
private theorem stmtGuards_embed {P : PureExpr} : ∀ s : Stmt P (Cmd P),
    stmtGuards (embedStmt s) = stmtGuards s
  | .cmd _ => rfl
  | .block _ b _ => by simp only [embedStmt, stmtGuards]; exact blockGuards_embed b
  | .ite (.det _) t f _ => by simp only [embedStmt, stmtGuards, blockGuards_embed]
  | .ite .nondet t f _ => by simp only [embedStmt, stmtGuards, blockGuards_embed]
  | .loop _ _ _ b _ => by simp only [embedStmt, stmtGuards]; exact blockGuards_embed b
  | .exit _ _ => rfl
  | .typeDecl _ _ => rfl

/-- The guards of an embedded list are its guards. -/
private theorem blockGuards_embed {P : PureExpr} : ∀ ss : List (Stmt P (Cmd P)),
    blockGuards (embedStmts ss) = blockGuards ss
  | [] => rfl
  | s :: ss => by simp only [embedStmts, blockGuards, stmtGuards_embed, blockGuards_embed]
end

/-- **The parts of the blocks of the lowering of a renamed body**: for a call-free, loop-free
    list, every command of a block of `stmtsToCFG ss` is a command of `ss` or the declaration of
    a generated guard, and every branch guard is `true`, a deterministic guard of `ss`, or a
    generated guard. -/
theorem lower_parts (ss : Core.Statements) (hnc : Core.Statements.noCalls ss = true)
    (hnl : Block.noLoops ss = true) :
    ∀ lb ∈ (Imperative.stmtsToCFG (P := Core.Expression) (CmdT := Core.Command) ss).blocks,
      (∀ c ∈ lb.2.cmds, c ∈ blockCmds ss ∨ ∃ g md, c = .cmd (.init (HasIdent.ident
        (P := Core.Expression) (StringGenState.gen nondetItePrefix g).1) HasBool.boolTy
          .nondet md)) ∧
      ∀ g lt lf md, lb.2.transfer = .condGoto g lt lf md →
        g = HasBool.tt ∨ g ∈ blockGuards ss ∨ IsGuardVar g := by
  obtain ⟨bs, -, hemb⟩ := Core.noCalls_projectStmts hnc
  have hnlB : Block.noLoops bs = Bool.true := by rw [← embedStmts_noLoops, hemb]; exact hnl
  have hg : Imperative.stmtsToCFG (P := Core.Expression) (CmdT := Core.Command) ss =
      embedCFG (Imperative.stmtsToCFG bs) := by
    rw [← hemb]; exact Imperative.stmtsToCFG_embed bs hnlB
  let lend := (StringGenState.gen endPrefix StringGenState.emp).1
  let gen0 := (StringGenState.gen endPrefix StringGenState.emp).2
  let r := stmtsToBlocks lend bs ([] : List (Option String × String))
    ([] : List (Cmd Core.Expression)) gen0
  have hcfg : Imperative.stmtsToCFG bs = { entry := r.1.1, blocks := r.1.2 ++
      [(lend, { cmds := [], transfer := .finish .empty })] } := by
    simp [Imperative.stmtsToCFG, stmtsToCFGM]; rfl
  have hr : stmtsToBlocks lend bs [] [] gen0 = ((r.1.1, r.1.2), r.2) := rfl
  have hp := stmtsToBlocks_parts lend bs [] [] gen0 r.2 r.1.1 r.1.2 hr hnlB
  rw [hg, hcfg]
  intro lb hlb
  simp only [embedCFG, List.map_append, List.mem_append, List.mem_map, List.mem_singleton] at hlb
  rcases hlb with ⟨lb0, h0, rfl⟩ | ⟨lb0, rfl, rfl⟩
  · obtain ⟨hc, hgd⟩ := hp lb0 h0
    refine ⟨fun c hc' => ?_, fun g lt lf md ht => ?_⟩
    · simp only [embedDetBlock, List.mem_map] at hc'
      obtain ⟨c0, hc0, rfl⟩ := hc'
      rcases hc c0 hc0 with h | h | ⟨g, md, rfl⟩
      · cases h
      · exact .inl (hemb ▸ blockCmds_embed bs ▸ List.mem_map_of_mem h)
      · exact .inr ⟨g, md, rfl⟩
    · rcases hgd g lt lf md ht with h | h | h
      · exact .inl h
      · exact .inr (.inl (hemb ▸ (blockGuards_embed bs).symm ▸ h))
      · exact .inr (.inr h)
  · exact ⟨fun c h => by simp [embedDetBlock] at h, fun g lt lf md ht => by cases ht⟩

end
end StructuredToUnstructuredCorrect.S2UTrace

/-! ## Scoped typing of a concatenation

Splitting the scoped typing of a concatenation (`extS`), typing a flat list of commands under one
typing (`flat_cmdOK`), and the declared names of a list (`block_declaredTypes_names`). -/

namespace Core.PassiveVC
open Imperative
public section

/-- The typing `Γ` extended, statement after statement, with the declarations of `ss` in the
    scope of `ss`. -/
@[expose] def extS (Γ : VarTyping Expression) (ss : Statements) : VarTyping Expression :=
  ss.foldl (fun Γ s => Γ.extend (Stmt.typedDefinedVars (P := Expression) s)) Γ

/-- `Block.rhsTyped` of a concatenation gives that of its parts. -/
private theorem rhsTyped_append {Γ : VarTyping Expression} : ∀ {a b : Statements},
    Block.rhsTyped Expression.Typed Γ (a ++ b) →
      Block.rhsTyped Expression.Typed Γ a ∧ Block.rhsTyped Expression.Typed (extS Γ a) b
  | [], _, h => ⟨trivial, h⟩
  | _ :: _, _, h => (rhsTyped_append h.2).imp_left fun h' => ⟨h.1, h'⟩

/-- `Block.fvarTypesWellAnnotated` of a concatenation gives that of its parts. -/
private theorem fvarTypes_append {Γ : VarTyping Expression} : ∀ {a b : Statements},
    Block.fvarTypesWellAnnotated Γ (a ++ b) →
      Block.fvarTypesWellAnnotated Γ a ∧ Block.fvarTypesWellAnnotated (extS Γ a) b
  | [], _, h => ⟨trivial, h⟩
  | _ :: _, _, h => (fvarTypes_append h.2).imp_left fun h' => ⟨h.1, h'⟩

/-- `Block.nondetGround` of a concatenation gives that of its parts. -/
private theorem nondetGround_append {N : Expression.Ident → Prop} {Γ : VarTyping Expression} :
    ∀ {a b : Statements}, Block.nondetGround GroundTy N Γ (a ++ b) →
      Block.nondetGround GroundTy N Γ a ∧ Block.nondetGround GroundTy N (extS Γ a) b
  | [], _, h => ⟨trivial, h⟩
  | _ :: _, _, h => (nondetGround_append h.2).imp_left fun h' => ⟨h.1, h'⟩

/-- A typing of `extS Γ ss` is one of `Γ` or one of a declaration of `ss`. -/
private theorem extS_some {Γ : VarTyping Expression} : ∀ {ss : Statements} {y : Expression.Ident}
    {T : Expression.Ty}, extS Γ ss y = some T →
      Γ y = some T ∨ (y, T) ∈ ss.flatMap (Stmt.typedDefinedVars (P := Expression))
  | [], _, _, h => .inl h
  | s :: ss, y, T, h => by
    rcases extS_some (Γ := Γ.extend (Stmt.typedDefinedVars (P := Expression) s)) h with h | h
    · unfold VarTyping.extend at h
      split at h
      · rename_i d hd
        cases h
        have hy : d.1 = y := by simpa using List.find?_some hd
        exact .inr (List.mem_flatMap.2 ⟨s, List.mem_cons_self,
          hy ▸ List.mem_of_find?_eq_some hd⟩)
      · exact .inl h
    · exact .inr (List.mem_flatMap.2 ((List.mem_flatMap.1 h).imp fun _ h =>
        ⟨List.mem_cons_of_mem _ h.1, h.2⟩))

/-- `extS Γ ss` agrees with `Γ` on a name no statement of `ss` declares. -/
private theorem extS_of_not_mem {Γ : VarTyping Expression} : ∀ {ss : Statements}
    {y : Expression.Ident},
    (∀ s ∈ ss, y ∉ (Stmt.typedDefinedVars (P := Expression) s).map Prod.fst) →
      extS Γ ss y = Γ y
  | [], _, _ => rfl
  | s :: ss, y, h => by
    show extS (Γ.extend _) ss y = Γ y
    rw [extS_of_not_mem fun s' hs' => h s' (List.mem_cons_of_mem _ hs'),
      VarTyping.extend_of_not_mem (h s List.mem_cons_self)]

/-- **A command typed in scope is typed under a larger typing**: a command typed in the scope
    `Γs` is typed (`CmdOK`) under every typing that types each variable `Γs` types at the same
    type. -/
private theorem cmdOK_of_local {Γ Γs : VarTyping Expression} {N : Expression.Ident → Prop}
    (hle : ∀ y T, Γs y = some T → Γ y = some T) {c : Command}
    (hr : CmdExt.rhsTyped Expression.Typed Γs c) (hk : CmdExt.condsTyped Expression.Typed c)
    (ha : Γs.annotates (HasTypedVarsImp.typedReadVars (P := Expression) c))
    (hn : CmdExt.nondetGround GroundTy N Γs c) : CmdOK Γ c := by
  refine ⟨?_, hk, VarTyping.annotates_mono hle ha, ?_⟩
  · rcases c with (⟨x, ty, (_ | _), md⟩ | ⟨x, (_ | _), md⟩ | _ | _ | _) | _
    all_goals first | exact hr | trivial | skip
    obtain ⟨T, hT, he⟩ := hr
    exact ⟨T, hle x T hT, he⟩
  · rcases c with (⟨x, ty, (_ | _), md⟩ | ⟨x, (_ | _), md⟩ | _ | _ | _) | _
    all_goals first | trivial | skip
    · exact hn.2 (hn.1 trivial)
    · obtain ⟨T, hT, hg⟩ := hn.2 (hn.1 trivial)
      exact ⟨T, hle x T hT, hg⟩

/-- **A flat list of commands typed in scope is typed under one typing**: when the scoped typing
    of `cs` is at its start below `Γ`, and `Γ` types each declaration of `cs` at its type,
    every command of `cs` is typed under `Γ`. -/
private theorem flat_cmdOK {Γ : VarTyping Expression} {N : Expression.Ident → Prop} :
    ∀ {cs : List Command} {Γs : VarTyping Expression},
    Block.rhsTyped Expression.Typed Γs (cs.map Stmt.cmd) →
    Block.condsTyped Expression.Typed (cs.map Stmt.cmd) →
    Block.fvarTypesWellAnnotated Γs (cs.map Stmt.cmd) →
    Block.nondetGround GroundTy N Γs (cs.map Stmt.cmd) →
    (∀ y T, Γs y = some T → Γ y = some T) →
    (∀ c ∈ cs, ∀ xt ∈ Stmt.typedDefinedVars (P := Expression) (Stmt.cmd c), Γ xt.1 = some xt.2) →
    ∀ c ∈ cs, CmdOK Γ c
  | [], _, _, _, _, _, _, _, _, h => nomatch h
  | c :: cs, Γs, hr, hk, ha, hn, hle, hd, c', hc' => by
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact cmdOK_of_local hle hr.1 hk.1 ha.1 hn.1
    · refine flat_cmdOK hr.2 hk.2 ha.2 hn.2 (fun y T hy => ?_)
        (fun c h => hd c (List.mem_cons_of_mem _ h)) c' hc'
      unfold VarTyping.extend at hy
      split at hy
      · rename_i d hd'
        cases hy
        have hy : d.1 = y := by simpa using List.find?_some hd'
        exact hy ▸ hd c List.mem_cons_self d (List.mem_of_find?_eq_some hd')
      · exact hle y T hy

mutual
/-- The names of the declarations of a statement are the names it declares. -/
private theorem stmt_declaredTypes_names : ∀ s : Statement,
    (Stmt.declaredTypes (P := Expression) s).map Prod.fst =
      Stmt.definedVars (C := Command) s false
  | .cmd c => by
    rcases c with (_ | _ | _ | _ | _) | _ <;> rfl
  | .block _ b _ => block_declaredTypes_names b
  | .ite _ t f _ => by
    simp only [Stmt.declaredTypes, Stmt.definedVars, List.map_append, block_declaredTypes_names,
      Bool.false_eq_true, ite_false]
  | .loop _ _ _ b _ => block_declaredTypes_names b
  | .exit _ _ => rfl
  | .typeDecl _ _ => rfl

/-- The names of the declarations of a list are the names it declares. -/
private theorem block_declaredTypes_names : ∀ ss : Statements,
    (Block.declaredTypes (P := Expression) ss).map Prod.fst =
      Block.definedVars (C := Command) ss false
  | [] => rfl
  | s :: ss => by
    simp only [Block.declaredTypes, Block.definedVars, List.map_append, stmt_declaredTypes_names,
      block_declaredTypes_names]
end

mutual
/-- A declaration among the commands of a statement is one of its declarations. -/
private theorem stmt_mem_declaredTypes : ∀ (s : Statement) {x : Expression.Ident}
    {ty : Expression.Ty}
    {e : ExprOrNondet Expression} {md : MetaData Expression},
    CmdExt.cmd (.init x ty e md) ∈ stmtCmds s → (x, ty) ∈ Stmt.declaredTypes (P := Expression) s
  | .cmd _, _, _, _, _, h => by
    rcases List.mem_singleton.1 h with rfl
    exact List.mem_singleton_self _
  | .block _ b _, _, _, _, _, h => block_mem_declaredTypes b h
  | .ite _ t f _, _, _, _, _, h => by
    simp only [stmtCmds, List.mem_append] at h
    exact List.mem_append.2 (h.imp (block_mem_declaredTypes t) (block_mem_declaredTypes f))
  | .loop _ _ _ b _, _, _, _, _, h => block_mem_declaredTypes b h
  | .exit _ _, _, _, _, _, h => nomatch h
  | .typeDecl _ _, _, _, _, _, h => nomatch h

/-- A declaration among the commands of a list is one of its declarations. -/
private theorem block_mem_declaredTypes : ∀ (ss : Statements) {x : Expression.Ident}
    {ty : Expression.Ty} {e : ExprOrNondet Expression} {md : MetaData Expression},
    CmdExt.cmd (.init x ty e md) ∈ blockCmds ss →
      (x, ty) ∈ Block.declaredTypes (P := Expression) ss
  | [], _, _, _, _, h => nomatch h
  | s :: ss, _, _, _, _, h => by
    simp only [blockCmds, List.mem_append] at h
    exact List.mem_append.2 (h.imp (stmt_mem_declaredTypes s) (block_mem_declaredTypes ss))
end

/-- In a list of pairs with distinct first components, a first component determines the
    second. -/
private theorem snd_eq_of_nodup {α β : Type} : ∀ {d : List (α × β)}, (d.map Prod.fst).Nodup →
    ∀ {a : α} {b b' : β}, (a, b) ∈ d → (a, b') ∈ d → b = b'
  | [], _, _, _, _, h, _ => nomatch h
  | q :: d, hnd, a, b, b', h, h' => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 h with rfl | h1 <;> rcases List.mem_cons.1 h' with he | h2
    · cases he; rfl
    · exact absurd (List.mem_map_of_mem (f := Prod.fst) h2) hnd.1
    · subst he; exact absurd (List.mem_map_of_mem (f := Prod.fst) h1) hnd.1
    · exact snd_eq_of_nodup hnd.2 h1 h2

/-- A typing extended with definitions of distinct names types each name at its definition. -/
private theorem extend_of_mem_nodup {Γ : VarTyping Expression} {d : List
    (CoreIdent × Expression.Ty)}
    (hnd : (d.map Prod.fst).Nodup) {x : CoreIdent} {T : Expression.Ty} (h : (x, T) ∈ d) :
    Γ.extend d x = some T := by
  unfold VarTyping.extend
  split
  · rename_i q hq
    have hqx : q.1 = x := by simpa using List.find?_some hq
    have hqm := List.mem_of_find?_eq_some hq
    obtain ⟨q1, q2⟩ := q
    simp only at hqx
    subst hqx
    rw [snd_eq_of_nodup hnd hqm h]
  · rename_i hn
    exact absurd (List.find?_eq_none.1 hn (x, T) h) (by simp)

end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative
public section

open StructuredToUnstructuredCorrect.S2UTrace in
/-- A guard name `stmtsToBlocks` generates for a nondeterministic conditional is under the
    reserved prefix. -/
private theorem gen_not_noS2U (g : StringGenState) :
    ¬ NoS2U (HasIdent.ident (P := Core.Expression)
      (StringGenState.gen StructuredToUnstructured.nondetItePrefix g).1) := fun hn => by
  have h := hn _ rfl
  have he : (StringGenState.gen StructuredToUnstructured.nondetItePrefix g).1 =
      StructuredToUnstructured.s2uPrefix ++ ("nondet_ite$" ++ "_" ++
        toString (Counter.genCounter g.cs).1) := by
    simp only [StringGenState.gen, StructuredToUnstructured.nondetItePrefix, String.append_assoc]
  rw [he, String.toList_append,
    List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)] at h
  cases h

/-- The declared names of a command statement are the names its declarations declare. -/
private theorem typedDefs_names (c : Command) :
    (Stmt.typedDefinedVars (P := Expression) (Stmt.cmd c)).map Prod.fst =
      Command.definedVars c := by
  rcases c with (_ | _ | _ | _ | _) | _ <;> rfl

/-- Typing a snapshot read keeps the declaration. -/
private theorem typedDefs_typeOld (c : Command) :
    Stmt.typedDefinedVars (P := Expression) (Stmt.cmd (Command.typeOldSnapshot c)) =
      Stmt.typedDefinedVars (P := Expression) (Stmt.cmd c) := by
  unfold Command.typeOldSnapshot
  split
  · split <;> rfl
  · rfl

/-- `annBare` keeps the declaration of a command. -/
private theorem annBare_init {c : Command} {x : Expression.Ident} {ty : Expression.Ty}
    {e : ExprOrNondet Expression} {md : MetaData Expression}
    (h : annBare c = .cmd (.init x ty e md)) : ∃ e', c = .cmd (.init x ty e' md) := by
  revert h
  unfold annBare
  split
  · intro h
    simp only [CmdExt.cmd.injEq, Cmd.init.injEq] at h
    obtain ⟨rfl, rfl, -, rfl⟩ := h
    exact ⟨_, rfl⟩
  · exact fun h => ⟨e, h⟩

/-- The names the top-level statements of `typeOldSnapshots ss` declare are declared by
    `ss`. -/
private theorem tdv_typeOldSnapshots : ∀ (ss : Statements), ∀ s ∈ typeOldSnapshots ss,
    ∀ y ∈ (Stmt.typedDefinedVars (P := Expression) s).map Prod.fst,
      y ∈ Block.initVars (C := Command) ss
  | [], _, h, _, _ => nomatch h
  | s0 :: ss, s, hs, y, hy => by
    simp only [typeOldSnapshots, List.map_cons, List.mem_cons] at hs
    rcases hs with rfl | hs
    · simp only [Block.initVars, Block.definedVars, List.mem_append]
      left
      cases s0 with
      | cmd c =>
        rw [typedDefs_typeOld, typedDefs_names] at hy
        exact hy
      | _ => simp [Stmt.typedDefinedVars] at hy
    · simp only [Block.initVars, Block.definedVars, List.mem_append]
      exact .inr (tdv_typeOldSnapshots ss s hs y hy)

/-- An annotated read of an expression is one of its free variables. -/
private theorem mem_getFvars_of_typed {e : Expression.Expr} {y : Expression.Ident}
    {T : Expression.Ty} (h : (y, T) ∈ HasFvars.getTypedFvars (P := Expression) e) :
    y ∈ HasFvars.getFvars (P := Expression) e := by
  simp only [HasFvars.getTypedFvars, Expression.typedFvars, List.mem_filterMap,
    Option.map_eq_some_iff] at h
  obtain ⟨⟨z, τ?⟩, hz, τ, -, he⟩ := h
  obtain rfl : z = y := (Prod.mk.inj he).1
  show z ∈ Lambda.LExpr.LExpr.getVars e
  rw [Lambda.getVars_eq_freeVars_idents]
  exact List.mem_map_of_mem hz

/-- **The bracketed lowering of a checked structured body is well typed, bare guards allowed**:
    for a procedure `p` with the structured body `body` on which `procObligations` succeeds,
    whose checking list `verifyStmts p body` meets `StructuredPre`, the bracketed lowering
    `verifyCFG p g` of `body` is well typed under one typing of its variables, each branch guard
    a Boolean expression or a bare Boolean variable (`CFGWellTypedN`). -/
theorem structured_cfgWellTypedN {p : Procedure} {body : Statements} {o : Bool}
    (hb : p.body = .structured body o) {method : PassiveVCGen.VcMethod}
    {prefixes avoid : List String} {vc : PassiveVCGen.DefVC Expression}
    (h : procObligations method prefixes p avoid = .ok vc)
    (hpre : StructuredPre (verifyStmts p body)) {g : DetCFG}
    (hlow : lowerStructured p.header.name.name (structuredParams p) body = .ok g) :
    ∃ Γ, CFGWellTypedN Γ (verifyCFG p g) := by
  obtain ⟨hfind, hbn, hcr, hnc, hnl, -⟩ := procObligations_structured hb h
  obtain ⟨hshape, rfl⟩ := lowerStructured_ok hlow
  obtain ⟨-, hivB⟩ := body_facts hpre
  obtain ⟨-, ⟨⟨hR, hK, hA⟩, N, hN⟩, -, -⟩ := hpre
  generalize hss1 : ((uniquifyLabels [] body).run ({}, {})).1 = ss1 at hshape ⊢
  have hsrc : SrcL ss1 (typeOldSnapshots body) :=
    hss1 ▸ srcL_uniquifyLabels [] body _ (srcL_typeOldSnapshots body)
  obtain ⟨hk1, hk2, hk3, -⟩ : KeepsShape body ss1 := hss1 ▸ uniquifyLabels_keeps [] body _
  have hnc1 : Statements.noCalls ss1 = true := hk1.trans hnc
  have hnl1 : Block.noLoops ss1 = true := hk2.trans hnl
  generalize hst0 : (({} : Std.HashSet String),
    Std.HashSet.ofList (Statements.varNames body ++ structuredParams p),
    ({} : Std.HashMap String Nat)) = st0 at hshape ⊢
  have hwf0 : UState.WF st0 := by subst hst0; intro n hn; simp at hn
  obtain ⟨R', hrel⟩ := uniquifyInits_listRelI (fun _ => True) {} ss1 st0 hnl1 hnc1
    fun _ _ _ => trivial
  obtain ⟨hncS, hnlS, hivS⟩ := ListRelI.shape hrel hwf0
  have huniqS := uniquifyInits_uniqueInits {} ss1 st0 hnl1 hnc1 hwf0
  generalize hss' : ((uniquifyInits {} ss1).run st0).1 = ss'
    at hshape hncS hnlS hivS huniqS hrel ⊢
  simp only [StructuredToUnstructured.shapeError?] at hshape
  split at hshape
  · cases hshape
  split at hshape
  · cases hshape
  split at hshape
  · cases hshape
  rename_i hres
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hres
  generalize hreqs : headerTypeDecls p.header ++ oldSnapshotDecls p.header ++
    requiresAssumes p.spec = reqs
  have hpref : ProcBodyVerify.paramInits p.header ++ ProcBodyVerify.oldInits p.header ++
      (Check.assumes p.spec.preconditions).map Stmt.cmd = reqs.map Stmt.cmd := by
    rw [← hreqs, headerTypeDecls_eq, oldSnapshotDecls_eq, requiresAssumes_eq]
    simp [ProcBodyVerify.paramInits, ProcBodyVerify.oldInits, Check.assumes,
      HasPassiveCmds.assume, List.map_map, Function.comp_def, Statement.init]
  have hsplit : typeOldSnapshots (verifyStmts p body) =
      (reqs.map Command.typeOldSnapshot).map Stmt.cmd ++ (typeOldSnapshots body ++
        ((Check.asserts p.spec.postconditions).map Command.typeOldSnapshot).map Stmt.cmd) := by
    rw [verifyStmts_split, hpref]
    simp only [typeOldSnapshots, List.map_append, List.map_map]
    rfl
  rw [hsplit] at hR hK hA hN
  obtain ⟨hRP, hRr⟩ := rhsTyped_append hR
  obtain ⟨hRB, hRA⟩ := rhsTyped_append hRr
  obtain ⟨hKP, hKr⟩ := (Imperative.Block.condsTyped_append _ _).1 hK
  obtain ⟨hKB, hKA⟩ := (Imperative.Block.condsTyped_append _ _).1 hKr
  obtain ⟨hAP, hAr⟩ := fvarTypes_append hA
  obtain ⟨hAB, hAA⟩ := fvarTypes_append hAr
  obtain ⟨hNP, hNr⟩ := nondetGround_append hN
  obtain ⟨hNB, hNA⟩ := nondetGround_append hNr
  generalize hBT : reqs.flatMap (fun c => Stmt.typedDefinedVars (P := Expression) (Stmt.cmd c)) =
    BT
  generalize hOT : Block.declaredTypes (P := Expression) ss' = OT at hrel
  -- names
  have hBTn : BT.map Prod.fst = bracketDeclNames p.header := by
    have hRA0 : (requiresAssumes p.spec).flatMap
        (HasVarsImp.definedVars (P := Expression) · false) = [] := by
      rw [requiresAssumes_eq]
      simp [List.flatMap_map, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars]
    have hf : (fun a : Command => (Stmt.typedDefinedVars (P := Expression)
        (Stmt.cmd a)).map Prod.fst) = (HasVarsImp.definedVars (P := Expression) · false) :=
      funext typedDefs_names
    rw [← hBT, List.map_flatMap, hf, ← hreqs, List.flatMap_append, hRA0, List.append_nil]
    rfl
  have hOTn : OT.map Prod.fst = Block.initVars (C := Command) ss' := by
    rw [← hOT]; exact block_declaredTypes_names ss'
  have hdisj : ∀ x ∈ Block.initVars (C := Command) ss', x ∉ bracketDeclNames p.header :=
    fun x hI hxD => by
      rcases hivS x hI with h1 | h2
      · exact hivB x (hk3 ▸ h1) hxD
      · subst hst0
        exact h2 (Std.HashSet.mem_ofList.2 (List.elem_iff.2
          (List.mem_append_right _ (name_mem_params hxD))))
  have hnd : ((BT ++ OT).map Prod.fst).Nodup := by
    rw [List.map_append, hBTn, hOTn]
    exact List.nodup_append.2 ⟨hbn, huniqS, fun a ha b hb hab => hdisj b hb (hab ▸ ha)⟩
  generalize hΓ : VarTyping.extend (fun _ => some HasBool.boolTy) (BT ++ OT) = Γ
  have hΓBT : ∀ xt ∈ BT, Γ xt.1 = some xt.2 := fun xt h =>
    hΓ ▸ extend_of_mem_nodup hnd (List.mem_append_left _ h)
  have hΓOT : ∀ x T, (x, T) ∈ OT → Γ x = some T := fun x T h =>
    hΓ ▸ extend_of_mem_nodup hnd (List.mem_append_right _ h)
  have hΓdef : ∀ x, x ∉ bracketDeclNames p.header → x ∉ Block.initVars (C := Command) ss' →
      Γ x = some HasBool.boolTy := fun x h1 h2 => by
    rw [← hΓ, VarTyping.extend_of_not_mem]
    rw [List.map_append, hBTn, hOTn, List.mem_append]
    exact fun h => h.elim h1 h2
  -- the parameters' and snapshots' typing
  have hP_tdv : ((reqs.map Command.typeOldSnapshot).map Stmt.cmd).flatMap
      (Stmt.typedDefinedVars (P := Expression)) = BT := by
    rw [← hBT, List.map_map, List.flatMap_map]
    exact congrArg reqs.flatMap (funext typedDefs_typeOld)
  have hΓp : ∀ y T, extS (fun _ => none) ((reqs.map Command.typeOldSnapshot).map Stmt.cmd) y =
      some T → Γ y = some T := fun y T hy => by
    rcases extS_some hy with h | h
    · cases h
    · exact hΓBT (y, T) (hP_tdv ▸ h)
  -- the entry commands
  have hreqOK : ∀ c ∈ reqs, CmdOK Γ (Command.typeOldSnapshot c) := fun c hc =>
    flat_cmdOK hRP hKP hAP hNP (fun _ _ h => nomatch h) (fun c' hc' xt hxt => by
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc'
      rw [typedDefs_typeOld] at hxt
      exact hΓBT xt (hBT ▸ List.mem_flatMap.2 ⟨c0, hc0, hxt⟩)) _ (List.mem_map_of_mem hc)
  have hannReq : ∀ c ∈ reqs, annBare c = Command.typeOldSnapshot c := fun c hc => by
    rw [← hreqs, headerTypeDecls_eq, oldSnapshotDecls_eq, requiresAssumes_eq] at hc
    simp only [List.mem_append, List.mem_map] at hc
    rcases hc with (⟨q, -, rfl⟩ | ⟨q, -, rfl⟩) | ⟨q, -, rfl⟩
    · rfl
    · simp [annBare, Command.typeOldSnapshot]
    · rfl
  -- the body
  have hbodyOK := listRelI_typed hrel hsrc ⟨hRB, hKB, hAB, hNB⟩
    ⟨hwf0, fun y T hy => by rw [Renames.ident_of_none (by simp)]; exact hΓp y T hy,
      fun y p hp => by simp at hp, fun n p hp => by simp at hp⟩
    fun x T hx => hΓOT x T (hOT ▸ hx)
  -- the returning commands
  have hAsh : ∀ c ∈ Check.asserts (C := Command) p.spec.postconditions,
      Command.typeOldSnapshot c = c ∧ Stmt.typedDefinedVars (P := Expression) (Stmt.cmd c) = [] :=
    fun c hc => by
      obtain ⟨⟨l, chk⟩, -, rfl⟩ := List.mem_map.1 hc
      dsimp only
      cases chk.attr <;> exact ⟨rfl, rfl⟩
  have hE := flat_cmdOK (Γ := extS (extS (fun _ => none)
      ((reqs.map Command.typeOldSnapshot).map Stmt.cmd)) (typeOldSnapshots body))
    hRA hKA hAA hNA (fun _ _ h => h) (fun c hc xt hxt => by
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
      rw [typedDefs_typeOld, (hAsh c0 hc0).2] at hxt
      cases hxt)
  have hensOK : ∀ c ∈ ensuresCmds p.spec, CmdOK Γ c ∧ annBare c = c ∧
      ∀ x ty e md, c = .cmd (.init x ty e md) → False := by
    intro c hc
    have hrd := (ens_vars hcr c hc).2.2.2
    rw [ensuresCmds_eq] at hc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc
    have hq' := List.mem_filter.1 hq
    simp only [decide_eq_true_eq] at hq'
    have hmem : (.cmd (.assert q.1 q.2.expr q.2.md) : Command) ∈
        Check.asserts p.spec.postconditions :=
      List.mem_map.2 ⟨q, hq'.1, by simp only [hq'.2]; rfl⟩
    obtain ⟨-, hk, ha, -⟩ := hE _ (List.mem_map.2 ⟨_, hmem, (hAsh _ hmem).1⟩)
    refine ⟨⟨trivial, hk, fun y T hy => ?_, trivial⟩, rfl, fun _ _ _ _ h => by simp at h⟩
    have h1 := ha y T hy
    rw [extS_of_not_mem fun s hs hy' => hivB y (tdv_typeOldSnapshots body s hs y hy')
      (hrd y (mem_getFvars_of_typed hy))] at h1
    exact hΓp y T h1
  -- the generated guards
  have hns : ∀ y ∈ Block.initVars (C := Command) ss',
      StructuredToUnstructuredCorrect.S2UTrace.NoS2U y :=
    fun y hy s hs => by
      simp only [Core.StructuredToUnstructured.initsAvoidReservedPrefixes, List.all_eq_true,
        Bool.not_eq_true', List.any_eq_false] at hres
      have h := hres y hy Imperative.StructuredToUnstructured.s2uPrefix
        (by simp [Imperative.StructuredToUnstructured.prefixesReserved])
      subst hs
      exact Bool.eq_false_iff.2 h
  have hs2u : ∀ gen, Γ (HasIdent.ident (P := Core.Expression)
      (StringGenState.gen StructuredToUnstructured.nondetItePrefix gen).1) =
        some HasBool.boolTy := fun gen =>
    hΓdef _ (fun hD => gen_not_noS2U gen (noS2U_of_params hfind hD))
      (fun hI => gen_not_noS2U gen (hns _ hI))
  have hparts := StructuredToUnstructuredCorrect.S2UTrace.lower_parts ss' hncS hnlS
  have hgood : ∀ c, (c ∈ reqs ∨ c ∈ ensuresCmds p.spec ∨
      ∃ lb ∈ (Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss').blocks,
        c ∈ lb.2.cmds) →
      CmdOK Γ (annBare c) ∧ ∀ x ty e md, c = .cmd (.init x ty e md) → Γ x = some ty := by
    rintro c (hc | hc | ⟨lb, hlb, hc⟩)
    · refine ⟨hannReq c hc ▸ hreqOK c hc, fun x ty e md he => hΓBT (x, ty) ?_⟩
      subst he
      exact hBT ▸ List.mem_flatMap.2 ⟨_, hc, List.mem_singleton_self _⟩
    · obtain ⟨hok, hann, hni⟩ := hensOK c hc
      exact ⟨by rw [hann]; exact hok, fun x ty e md he => (hni x ty e md he).elim⟩
    · rcases (hparts lb hlb).1 c hc with h | ⟨gen, md, rfl⟩
      · exact ⟨hbodyOK.1 c h, fun x ty e md he =>
          hΓOT x ty (hOT ▸ block_mem_declaredTypes ss' (he ▸ h))⟩
      · refine ⟨⟨trivial, trivial, fun _ _ h => by
          simp [annBare, HasTypedVarsImp.typedReadVars, CmdExt.typedReadVars, Cmd.getTypedVars,
            ExprOrNondet.getTypedVars] at h, .bool, rfl, by decide⟩, fun x ty e md' he => ?_⟩
        simp only [CmdExt.cmd.injEq, Cmd.init.injEq] at he
        obtain ⟨rfl, rfl, -, -⟩ := he
        exact hs2u gen
  have hcl : ∀ cs : List Command, (∀ c ∈ cs, CmdOK Γ (annBare c) ∧
      ∀ x ty e md, c = .cmd (.init x ty e md) → Γ x = some ty) →
      (∃ f : Command → Command, (∀ c ∈ cs, CmdAnn c (f c)) ∧
        Statements.WellTyped Γ ((cs.map f).map Stmt.cmd)) ∧
      ∀ c ∈ cs, ∀ x ty e md, c = .cmd (.init x ty e md) → Γ x = some ty :=
    fun cs hG => ⟨⟨annBare, fun c _ => annBare_ann c, wellTyped_of_cmdOK _
      (fun c hc => by obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc; exact (hG c0 hc0).1)
      (fun c hc x ty e md he => by
        obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
        obtain ⟨e', rfl⟩ := annBare_init he
        exact (hG _ hc0).2 x ty e' md rfl)⟩, fun c hc => (hG c hc).2⟩
  have htt : GuardOK Γ HasBool.tt := ⟨Expression.Typed_tt, fun x τ h => by
    simp [HasBool.tt, Core.true, Lambda.LExpr.freeVars] at h⟩
  refine ⟨Γ, ?_⟩
  unfold verifyCFG
  rw [hreqs]
  intro lb hlb
  rcases mem_bracket hlb with ⟨lb0, h0, rfl⟩ | ⟨x, -, rfl⟩
  · obtain ⟨h1, h2⟩ := hcl (bblk (Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss')
        reqs (ensuresCmds p.spec) lb0.1 lb0.2).cmds fun c hc => hgood c (by
      rw [bblk_cmds] at hc
      simp only [List.mem_append] at hc
      rcases hc with (hc | hc) | hc
      · split at hc
        · exact .inl hc
        · cases hc
      · exact .inr (.inr ⟨lb0, h0, hc⟩)
      · rcases tailB_cmds _ _ lb0.2 with ht | ht <;> rw [ht] at hc
        · cases hc
        · exact .inr (.inl hc))
    refine ⟨h1, h2, fun gd lt lf md ht => ?_⟩
    rcases bblk_condGoto ht with ht | rfl
    · rcases (hparts lb0 h0).2 gd lt lf md ht with rfl | hg | ⟨gen, rfl⟩
      · exact .inl htt
      · exact .inl (hbodyOK.2 gd hg)
      · exact .inr ⟨_, _, rfl, hs2u gen⟩
    · exact .inl htt
  · obtain ⟨h1, h2⟩ := hcl (ensuresCmds p.spec) fun c hc => hgood c (.inr (.inl hc))
    exact ⟨h1, h2, fun _ _ _ _ ht => by cases ht⟩
