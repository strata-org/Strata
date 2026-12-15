/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.RefSimStructured
public import Strata.Languages.Core.FactoryEvalSoundWF
public import Strata.Languages.Core.Typing.Spec.TypingSpec
public import Strata.Languages.Core.PathExplorer.PhaseRun
import Strata.DL.Lambda.Denote.LExprAnnotatedProps
import all Strata.Languages.Core.Verifier
import all Strata.Languages.Core.PathExplorer.PhaseRun
import all Strata.Languages.Core.ProgramEval
import all Strata.Languages.Core.Env
import all Strata.Languages.Core.Factory
import all Strata.Transform.Simplify
import all Strata.Transform.Simplify.Expr
import all Strata.DL.Lambda.LState
import all Strata.DL.Lambda.Factory
import Strata.Util.ExceptProps
import Strata.DL.Lambda.LTyProps
import all Strata.DL.Util.FuncAttr
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.Denote.Assumptions
import all Strata.Languages.Core.Typing.Props.FactoryBeforeProcedureProps
import all Strata.Languages.Core.Typing.Props.TypingSpecProps
import all Strata.Languages.Core.InterpreterEvalSound
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer.RefSimStructured
import all Strata.Languages.Core.PathExplorer.RefSemEntry
import all Strata.Languages.Core.FactoryEvalSoundWF

/-! # Factories the path explorer's link to the reference semantics accepts

A factory each of whose functions is a function of `Core.Factory` or a user function meeting
`UserFuncWF` whose body mentions no type variable (`UserFuncGround`) meets `ExplorerFactoryOK`:
`programFactory_evalSoundWF` gives evaluator soundness, and `programFactory_keepsAnnGround`
shows that inlining such a body and running a concrete evaluator of `Core.Factory` keep ground
annotations. A well-typed user function without type parameters whose body annotates its
operators at instances of their types meets `UserFuncGround` (`userFuncGround_of_typed`).

`Core.Factory` meets `ExplorerFactoryOK` (`factory_explorerFactoryOK`). The factory the symexec
phase explores under (`symExecDeclEnv`), for a program without datatype declarations, holds
`Core.Factory`'s functions and, up to their attributes, those of the extra factory and those
the program declares (`symExecDeclEnv_factory_mem`); so it meets `ExplorerFactoryOK` when the
latter are well formed and meet `UserFuncGround` (`symExecDeclEnv_explorerFactoryOK`). For a
program without datatype declarations run without extra functions, it holds when the program
declares no function (`symExecDeclEnv_explorerFactoryOK_of_noFuncs`); for a well-typed one whose
functions are monomorphic, `PathExplorer/OpsTyped` proves it
(`symExecDeclEnv_explorerFactoryOK_of_typed`).

Key definitions: `UserFuncGround`. Key theorems: `programFactory_keepsAnnGround`,
`programFactory_explorerFactoryOK`, `userFuncGround_of_typed`, `factory_explorerFactoryOK`,
`symExecDeclEnv_explorerFactoryOK`, `symExecDeclEnv_explorerFactoryOK_of_noFuncs`. -/

open Lambda

namespace Core.SymExec

public section

/-- Replacing the annotations of a term none of whose annotations has a type variable by their
    images under a type substitution leaves the term as it is. -/
private theorem replaceUserProvidedType_subst_nil {S : Subst} :
    ∀ {e : Expression.Expr}, (∀ τ ∈ exprAnnotTys e, LMonoTy.freeVars τ = []) →
      LExpr.replaceUserProvidedType e (LMonoTy.subst S) = e
  | .const .., _ | .bvar .., _ => by simp only [LExpr.replaceUserProvidedType]
  | .op _ _ ty, h => by
    cases ty with
    | none => simp only [LExpr.replaceUserProvidedType, Option.map_none]
    | some τ =>
      simp only [LExpr.replaceUserProvidedType, Option.map_some,
        LMonoTy.subst_ground S τ (h τ (by simp))]
  | .read _ _ ty, h => by
    cases ty with
    | none =>
      simp only [LExpr.replaceUserProvidedType, Option.map_none, LocShape.mapChildren_identifier]
    | some τ =>
      simp only [LExpr.replaceUserProvidedType, Option.map_some, LocShape.mapChildren_identifier,
        LMonoTy.subst_ground S τ (h τ (by simp))]
  | .abs _ _ ty b, h => by
    have hb := replaceUserProvidedType_subst_nil (S := S) (e := b)
      fun τ hτ => h τ (by simp [hτ])
    cases ty with
    | none => simp only [LExpr.replaceUserProvidedType, Option.map_none, hb]
    | some τ =>
      simp only [LExpr.replaceUserProvidedType, Option.map_some, hb,
        LMonoTy.subst_ground S τ (h τ (by simp))]
  | .quant _ _ _ ty tr b, h => by
    have htr := replaceUserProvidedType_subst_nil (S := S) (e := tr)
      fun τ hτ => h τ (by simp [hτ])
    have hb := replaceUserProvidedType_subst_nil (S := S) (e := b)
      fun τ hτ => h τ (by simp [hτ])
    cases ty with
    | none => simp only [LExpr.replaceUserProvidedType, Option.map_none, htr, hb]
    | some τ =>
      simp only [LExpr.replaceUserProvidedType, Option.map_some, htr, hb,
        LMonoTy.subst_ground S τ (h τ (by simp))]
  | .app _ a b, h | .eq _ a b, h => by
    simp only [LExpr.replaceUserProvidedType,
      replaceUserProvidedType_subst_nil (S := S) (e := a)
        fun τ hτ => h τ (by simp [hτ]),
      replaceUserProvidedType_subst_nil (S := S) (e := b)
        fun τ hτ => h τ (by simp [hτ])]
  | .ite _ c t f, h => by
    simp only [LExpr.replaceUserProvidedType,
      replaceUserProvidedType_subst_nil (S := S) (e := c)
        fun τ hτ => h τ (by simp [hτ]),
      replaceUserProvidedType_subst_nil (S := S) (e := t)
        fun τ hτ => h τ (by simp [hτ]),
      replaceUserProvidedType_subst_nil (S := S) (e := f)
        fun τ hτ => h τ (by simp [hτ])]

/-- A type substitution leaves a term none of whose annotations has a type variable as it is. -/
private theorem applyTypeSubst_of_annotTyVars_nil {S : Subst} {e : Expression.Expr}
    (h : annotTyVars e = []) : e.applyTypeSubst S = e := by
  have h' : ∀ τ ∈ exprAnnotTys e, LMonoTy.freeVars τ = [] := fun τ hτ =>
    List.eq_nil_iff_forall_not_mem.2 fun v hv =>
      List.not_mem_nil (h ▸ List.mem_flatMap.2 ⟨τ, hτ, hv⟩ : v ∈ ([] : List String))
  unfold LExpr.applyTypeSubst
  split
  · rfl
  · exact replaceUserProvidedType_subst_nil h'

/-- A user function meeting `UserFuncWF` whose body mentions no type variable. -/
@[expose] def UserFuncGround (F : Lambda.Factory CoreLParams) (fn : Lambda.LFunc CoreLParams) :
    Prop :=
  UserFuncWF F fn ∧ ∀ body, fn.body = some body → annotTyVars body = []

open FactoryInterpModel in
/-- **A factory of `Core.Factory` functions and user functions meeting `UserFuncGround` keeps
    ground annotations** (`Factory.KeepsAnnGround`): inlining a body, which mentions no type
    variable, at arguments with ground annotations, and running a concrete evaluator of
    `Core.Factory`, which returns a constant, an argument, or an equality or conditional of
    those, give terms with ground annotations. -/
theorem programFactory_keepsAnnGround (F : Lambda.Factory CoreLParams)
    (hfns : ∀ fn ∈ F.toArray, fn ∈ Core.Factory.toArray ∨ UserFuncGround F fn) :
    Factory.KeepsAnnGround F := by
  have hmem : ∀ {e callee : Expression.Expr} {args fn},
      F.callOfLFunc e = some (callee, args, fn) → fn ∈ F.toArray := by
    intro e callee args fn hcall
    obtain ⟨m, name, ty, -, hf, -⟩ := Lambda.callOfLFunc_eq_some hcall
    exact (Lambda.FactoryG.getElem?_eq_some_iff'.1 hf).1
  refine ⟨fun e callee fnbody args fn tySubst hcall hb _ he _ => ?_,
    fun e callee e' args fn denotefn m hcall hce h he _ => ?_⟩
  · rcases hfns fn (hmem hcall) with hc | ⟨-, hg⟩
    · exact nomatch (all_bodies_none _ hc).symm.trans hb
    rw [applyTypeSubst_of_annotTyVars_nil (hg fnbody hb)]
    have hargs := LExpr.AnnGround.callOfLFunc_args he hcall
    have hbody : fnbody.AnnGround := LExpr.AnnGround.of_exprAnnotTys fun τ hτ =>
      List.eq_nil_iff_forall_not_mem.2 fun v hv =>
        List.not_mem_nil ((hg fnbody hb) ▸ List.mem_flatMap.2 ⟨τ, hτ, hv⟩ :
          v ∈ ([] : List String))
    exact LExpr.AnnGround.substFvarsLifting (fun x t ht =>
      hargs t (List.of_mem_zip (Map.find?_mem _ _ _ ht)).2) hbody
  · rcases hfns fn (hmem hcall) with hc | ⟨hu, -⟩
    · exact evalPres_of_mem hc hce h.symm LExpr.AnnGround (fun _ _ => trivial)
        (fun _ _ _ ha hb => ⟨ha, hb⟩) (fun _ _ _ _ hc ht he => ⟨hc, ht, he⟩)
        (LExpr.AnnGround.callOfLFunc_args he hcall)
    · exact nomatch hu.1.symm.trans hce

/-- **A factory of `Core.Factory` functions and user functions meeting `UserFuncGround` meets
    `ExplorerFactoryOK`**, when it is well formed. -/
theorem programFactory_explorerFactoryOK (F : Lambda.Factory CoreLParams)
    (hWF : Lambda.FactoryWF F)
    (hfns : ∀ fn ∈ F.toArray, fn ∈ Core.Factory.toArray ∨ UserFuncGround F fn) :
    ExplorerFactoryOK F :=
  ⟨programFactory_evalSoundWF F hWF fun fn h => (hfns fn h).imp id (·.1),
    programFactory_keepsAnnGround F hfns⟩

/-- A term each of whose free variables is annotated, at every type `tyMap` gives its name, is
    annotated by `tyMap`. -/
private theorem fvars_annotated_by_of_freeVars {tyMap : Map CoreIdent LMonoTy} :
    ∀ {e : Expression.Expr}, (∀ p ∈ LExpr.freeVars e, ∃ ty, p.2 = some ty ∧
      ∀ ty', Map.find? tyMap p.1 = some ty' → ty = ty') → fvars_annotated_by tyMap e
  | .const .., _ | .bvar .., _ | .op .., _ => trivial
  | .read _ x ty, h => by
    obtain ⟨t, ht, hm⟩ := h (x, ty) (by simp)
    simp only at ht
    subst ht
    exact hm
  | .abs _ _ _ b, h =>
    fvars_annotated_by_of_freeVars (e := b) fun p hp =>
      h p (by rw [LExpr.freeVars_abs_gen]; exact hp)
  | .quant _ _ _ _ tr b, h =>
    ⟨fvars_annotated_by_of_freeVars fun p hp => h p (by simp [hp]),
      fvars_annotated_by_of_freeVars fun p hp => h p (by simp [hp])⟩
  | .app _ a b, h | .eq _ a b, h =>
    ⟨fvars_annotated_by_of_freeVars fun p hp => h p (by simp [hp]),
      fvars_annotated_by_of_freeVars fun p hp => h p (by simp [hp])⟩
  | .ite _ c t f, h =>
    ⟨fvars_annotated_by_of_freeVars fun p hp => h p (by simp [hp]),
      fvars_annotated_by_of_freeVars fun p hp => h p (by simp [hp]),
      fvars_annotated_by_of_freeVars fun p hp => h p (by simp [hp])⟩

/-- **A well-typed user function without type parameters meets `UserFuncGround`**, when it has
    no concrete evaluator, is not a constructor, and its body annotates its operators at
    instances of their types in `F` (`opsInstantiated`): the body has the output type, annotates
    each free variable at the type of the parameter it names, mentions no type variable, and is
    inlined at the empty type substitution. -/
theorem userFuncGround_of_typed {F : Lambda.Factory CoreLParams} {fn : Lambda.LFunc CoreLParams}
    {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    (h : TypeSpec.FuncWellTyped C ts fn.toFunc) (hmono : fn.typeArgs = [])
    (hce : fn.concreteEval = none) (hc : fn.isConstr = false)
    (hops : ∀ body, fn.body = some body → opsInstantiated F body = true) :
    UserFuncGround F fn := by
  refine ⟨⟨hce, hc, fun body hb => ⟨(h.bodyTyped body hb).1, ?_, fun callee args S hS => ?_⟩⟩,
    fun body hb => ?_⟩
  · have ht := h.bodyTyped body hb
    refine fvars_annotated_by_of_freeVars fun p hp => ?_
    obtain ⟨ann, hann⟩ := Option.isSome_iff_exists.1 (ht.1.freeVars_annotated p.1 p.2 hp)
    refine ⟨ann, hann, fun ty' hf => ?_⟩
    have hd := ht.2.2.fvarsDeclared p.1 ann (hann ▸ hp)
    have hmem : (p.1, ty') ∈ fn.inputs.toList := Map.find?_mem _ _ _ hf
    have hfs := TypeSpec.formalsScope_find?_of_mem fn.inputs h.inputsNodup hmem
    have hpush : (TypeSpec.funcScopes ts fn.toFunc).find? p.1 = some (.forAll [] ty') := by
      simp only [TypeSpec.funcScopes]
      rw [Strata.Util.HMaps.find?_push, hfs]
      rfl
    rw [hd] at hpush
    cases hpush
    rfl
  · simp only [LFuncG.computeTypeSubst, hmono, List.isEmpty_nil, ↓reduceIte,
      Option.some.injEq] at hS
    subst hS
    simp only [LExpr.applyTypeSubst, Subst.hasEmptyScopes_empty, ↓reduceIte]
    exact opsConsistent_of_opsInstantiated (hops body hb)
  · refine List.eq_nil_iff_forall_not_mem.2 fun v hv => ?_
    have := h.annotsScoped body (by simp [Strata.DL.Util.Func.exprs, hb]) v hv
    rw [hmono] at this
    cases this

/-! ## The factory the symexec phase explores under -/

/-- Whether an attribute is `inline`. -/
private def isInlineAttr : Strata.DL.Util.FuncAttr → Bool
  | .inline => true
  | _ => false

/-- No function of `Core.Factory` has the `inline` attribute. -/
private theorem core_not_inline : ∀ f ∈ Core.Factory.toArray, f.attr.contains .inline = false := by
  intro f hf
  have hmem : f ∈ Core.WFFactoryArray.map (·.func) :=
    Lambda.FactoryG.ofArray_mem (a := Core.WFFactoryArray.map (·.func)) hf
  obtain ⟨wf, hwf, rfl⟩ := Array.mem_map.mp hmem
  rw [Array.mem_def] at hwf
  simp only [Core.WFFactoryArray, Array.toList_appendList] at hwf
  have h := (List.all_eq_true (p := fun wf => !wf.func.attr.toList.any isInlineAttr)).mp ?_ wf hwf
  · have hb : ∀ a, (Strata.DL.Util.FuncAttr.inline == a) = isInlineAttr a := by
      intro a; cases a <;> rfl
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false] at h
    rw [← Array.contains_toList, List.contains_eq_any_beq, List.any_eq_false]
    intro a ha
    rw [hb]
    simpa using h a ha
  · decide +kernel

/-- Weakening `inline` leaves a function of `Core.Factory` as it is. -/
private theorem stripInline_core (c : List String) {f : Lambda.LFunc CoreLParams}
    (hf : f ∈ Core.Factory.toArray) : Simplify.stripInline c f = f := by
  have h := core_not_inline f hf
  simp only [Simplify.stripInline, Simplify.stripInlineFunc, h, Bool.not_false, Bool.or_true,
    ↓reduceIte]

/-- Weakening `inline` changes at most a function's attributes. -/
private theorem stripInlineFunc_attr (c : List String) (f : Function) :
    ∃ a, Simplify.stripInlineFunc c f = { f with attr := a } := by
  unfold Simplify.stripInlineFunc
  split
  · exact ⟨f.attr, rfl⟩
  · exact ⟨_, rfl⟩

/-- A function `Env.addFactoryFunc` adds to an environment is the given one up to its
    attributes. -/
private theorem addFactoryFunc_mem {E E' : Env} {func : Lambda.LFunc CoreLParams}
    (h : E.addFactoryFunc func = .ok E') :
    ∀ g ∈ E'.factory.toArray, g ∈ E.factory.toArray ∨ ∃ a, g = { func with attr := a } := by
  simp only [Env.addFactoryFunc, Env.updateExprEnvM, Lambda.LState.addFactoryFunc,
    Lambda.LState.updateFactoryM, bind, Except.bind] at h
  repeat (split at h <;> try cases h)
  rename_i hv
  split at hv <;> cases hv
  rename_i ht
  exact fun g hg => (Lambda.FactoryG.mem_tryPush ht g hg).imp id fun h => ⟨_, h⟩

/-- Opening a lemma's `forall`s leaves the environment's factory as it is. -/
private theorem openForalls_go_factory :
    ∀ (n : Nat) (E : Env) (e : Expression.Expr),
      (Program.openForalls.go n E e).2.factory = E.factory := by
  intro n E e
  fun_induction Program.openForalls.go n E e with
  | case1 n E m name ty tr body x E' heq ih =>
    rw [ih]
    have h2 := congrArg Prod.snd heq
    simp only at h2
    rw [← h2]
    rfl
  | case2 => rfl

/-- The functions a successful run of `Env.addFactoryFunc` over the functions `fs` adds are
    theirs up to attributes. -/
private theorem foldlM_addFactoryFunc_mem {fs : List Function} {E E' : Env}
    (h : fs.foldlM (fun env func => env.addFactoryFunc func.toLFunc) E = .ok E') :
    ∀ g ∈ E'.factory.toArray, g ∈ E.factory.toArray ∨
      ∃ f ∈ fs, ∃ a, g = { f.toLFunc with attr := a } :=
  Except.foldlM_inv _ (fun (s : Env) => ∀ g ∈ s.factory.toArray, g ∈ E.factory.toArray ∨
      ∃ f ∈ fs, ∃ a, g = { f.toLFunc with attr := a }) fs E E' (fun _ h => .inl h)
    (fun _ f _ hf hs hs' g hg => (addFactoryFunc_mem hs' g hg).elim (hs g)
      fun ⟨a, ha⟩ => .inr ⟨f, hf, a, ha⟩) h

/-- **The functions the declaration evaluation adds**: a successful evaluation of
    declarations without procedures (`Program.eval.go`) ends in environments each of whose
    factory functions is the starting environment's or a function a declaration declares, up
    to its attributes. -/
private theorem eval_go_mem : ∀ (decls : List Decl) (declsE : Env) (stats : Statistics)
    (r : List Env × Statistics), Program.eval.go decls declsE stats = .ok r →
    (∀ q md, Decl.proc q md ∉ decls) →
    ∀ E' ∈ r.1, ∀ g ∈ E'.factory.toArray, g ∈ declsE.factory.toArray ∨
      ∃ d ∈ decls, ∃ f ∈ d.funcs, ∃ a, g = { f.toLFunc with attr := a }
  | [], declsE, stats, r, h, _ => by
    rw [Program.eval.go] at h
    obtain rfl := Except.ok.inj h
    intro E' hE' g hg
    rw [List.mem_singleton] at hE'
    subst hE'
    exact .inl hg
  | d :: rest, declsE, stats, r, h, hnp => by
    have comb : ∀ {E1 : Env} {stats1 : Statistics},
        (∀ g ∈ E1.factory.toArray, g ∈ declsE.factory.toArray ∨
          ∃ f ∈ d.funcs, ∃ a, g = { f.toLFunc with attr := a }) →
        Program.eval.go rest E1 stats1 = .ok r →
        ∀ E' ∈ r.1, ∀ g ∈ E'.factory.toArray, g ∈ declsE.factory.toArray ∨
          ∃ d' ∈ d :: rest, ∃ f ∈ d'.funcs, ∃ a, g = { f.toLFunc with attr := a } := by
      intro E1 stats1 h1 hgo E' hE' g hg
      rcases eval_go_mem rest E1 stats1 r hgo
          (fun q md hm => hnp q md (List.mem_cons_of_mem _ hm)) E' hE' g hg with
        hg1 | ⟨d', hd', f, hf, a, rfl⟩
      · rcases h1 g hg1 with hg0 | ⟨f, hf, a, rfl⟩
        · exact .inl hg0
        · exact .inr ⟨d, List.mem_cons_self, f, hf, a, rfl⟩
      · exact .inr ⟨d', List.mem_cons_of_mem _ hd', f, hf, a, rfl⟩
    have same : ∀ {E1 : Env}, E1.factory = declsE.factory →
        ∀ g ∈ E1.factory.toArray, g ∈ declsE.factory.toArray ∨
          ∃ f ∈ d.funcs, ∃ a, g = { f.toLFunc with attr := a } :=
      fun he g hg => .inl (he ▸ hg)
    cases d with
    | type t md =>
      rw [Program.eval.go] at h
      refine comb ?_ h
      exact same rfl
    | ax a md =>
      rw [Program.eval.go] at h
      split at h
      · exact absurd h nofun
      · refine comb ?_ h
        exact same rfl
    | distinct l es md =>
      rw [Program.eval.go] at h
      split at h
      · exact absurd h nofun
      · refine comb ?_ h
        exact same rfl
    | lemma l md =>
      rw [Program.eval.go] at h
      refine comb ?_ h
      exact same (openForalls_go_factory _ _ _)
    | proc q md => exact absurd List.mem_cons_self (hnp q md)
    | func f md =>
      rw [Program.eval.go] at h
      obtain ⟨E1, h1, h⟩ := (Except.bind_is_ok _ _ _).1 h
      exact comb (fun g hg => (addFactoryFunc_mem h1 g hg).imp id
        fun ⟨a, ha⟩ => ⟨f, List.mem_singleton_self _, a, ha⟩) h
    | recFuncBlock fs md =>
      rw [Program.eval.go] at h
      obtain ⟨u, -, h⟩ := (Except.bind_is_ok _ _ _).1 h
      obtain ⟨E1, h1, h⟩ := (Except.bind_is_ok _ _ _).1 h
      exact comb (foldlM_addFactoryFunc_mem h1) h

/-- **The factory `buildEnv` starts from**: for a program without datatype declarations, every
    function of the environment's factory is a function of the given factory, and the
    environment holds the program. -/
private theorem buildEnv_mem {options : VerifyOptions} {program : Program}
    {factory : Lambda.Factory CoreLParams} {E : Env} {stats : Statistics}
    (hdt : ∀ b md, Decl.type (.data b) md ∉ program.decls)
    (h : buildEnv options program factory = .ok (E, stats)) :
    (∀ g ∈ E.factory.toArray, g ∈ factory.toArray) ∧ E.program = program := by
  simp only [buildEnv, Lambda.LState.addFactory, Lambda.LState.updateFactoryM, bind, Except.bind,
    pure, Except.pure] at h
  split at h
  · cases h
  rename_i F0 hF0
  split at h
  · cases h
  rename_i E1 hE1
  simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  generalize hdl : List.filterMap _ program.decls = dl at hE1
  have hdl0 : dl = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun b hb => ?_
    rw [← hdl] at hb
    obtain ⟨d, hd, hb⟩ := List.mem_filterMap.1 hb
    split at hb
    · rename_i b' md
      exact hdt b' md hd
    · cases hb
  subst hdl0
  simp only [Env.addDatatypes, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hE1
  subst hE1
  refine ⟨fun g hg => ?_, rfl⟩
  split at hF0
  · cases hF0
  rename_i F1 hF1
  obtain rfl := Except.ok.inj hF0
  have hl : factory.toArray.toList.foldlM
      (fun (F : Lambda.Factory CoreLParams) fn => Lambda.FactoryG.tryPush F fn)
      (Lambda.LState.init (T := CoreLParams)).config.factory = .ok F1 := by
    rw [Array.foldlM_toList]; exact hF1
  rcases Lambda.FactoryG.mem_foldlM_tryPush _ _ _ hl g hg with h0 | h1
  · simp [Lambda.LState.init, Lambda.EvalConfig.init, Lambda.FactoryG.default] at h0
  · exact Array.mem_toList_iff.1 h1

/-- A declaration the declaration evaluation (`Program.eval.go`) walks for the symexec phase, `p`'s
    without its procedures with `inline` weakened, is no procedure and comes from a declaration of
    `p`: the same one if it declares a datatype, and one declaring its functions up to their
    attributes. -/
private theorem withoutInline_decl {c : List String} {p : Program} {d : Decl}
    (hd : d ∈ (Simplify.withoutInlineProgramWith c (symExecDeclProgram p)).decls) :
    ∃ d0 ∈ p.decls, (∀ q md, d ≠ .proc q md) ∧ (∀ b md, d = .type (.data b) md → d0 = d) ∧
      ∀ f ∈ d.funcs, ∃ f0 ∈ d0.funcs, ∃ a, f = { f0 with attr := a } := by
  obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd
  obtain ⟨hd0p, hnp⟩ := List.mem_filter.1 hd0
  refine ⟨d0, hd0p, ?_, ?_, ?_⟩
  · intro q md heq
    cases d0 with
    | proc => exact absurd hnp nofun
    | func | recFuncBlock => cases heq
    | _ => cases heq
  · intro b md heq
    cases d0 with
    | func | recFuncBlock => cases heq
    | _ => rfl
  · intro f hf
    cases d0 with
    | func f0 md =>
      simp only [Decl.funcs, List.mem_singleton] at hf
      obtain ⟨a, ha⟩ := stripInlineFunc_attr c f0
      exact ⟨f0, List.mem_singleton_self _, a, hf.trans ha⟩
    | recFuncBlock fs md =>
      simp only [Decl.funcs, List.mem_map] at hf
      obtain ⟨f0, hf0, rfl⟩ := hf
      obtain ⟨a, ha⟩ := stripInlineFunc_attr c f0
      exact ⟨f0, hf0, a, ha⟩
    | _ => simp [Decl.funcs] at hf

/-- **The functions of the factory the symexec phase explores under**: for a program without
    datatype declarations, every function of the factory of the declarations' environment
    (`symExecDeclEnv`) is a function of `Core.Factory`, or, up to its attributes, a function of
    `moreFns` or one a declaration of the program declares. -/
theorem symExecDeclEnv_factory_mem {options : VerifyOptions} {p : Program}
    {moreFns : Lambda.Factory CoreLParams} {E : Env}
    (hE : symExecDeclEnv options p moreFns = some E)
    (hdt : ∀ b md, Decl.type (.data b) md ∉ p.decls) :
    ∀ fn ∈ E.exprEnv.config.factory.toArray, fn ∈ Core.Factory.toArray ∨
      ∃ (g : Lambda.LFunc CoreLParams) (a : Array Strata.DL.Util.FuncAttr),
        fn = { g with attr := a } ∧
        (g ∈ moreFns.toArray ∨ ∃ d ∈ p.decls, ∃ f ∈ d.funcs, g = f.toLFunc) := by
  unfold symExecDeclEnv at hE
  split at hE
  · rename_i decls distincts deferred stats E0 hev
    obtain rfl := Option.some.inj hE
    unfold evalProgramDeclsWithEnv at hev
    obtain ⟨factory, hfac, hev⟩ := (Except.bind_is_ok _ _ _).1 hev
    obtain ⟨⟨E1, st1⟩, hb, hev⟩ := (Except.bind_is_ok _ _ _).1 hev
    obtain ⟨⟨pEs, st2⟩, hpe, hev⟩ := (Except.bind_is_ok _ _ _).1 hev
    dsimp only at hev
    have hE0 : ∃ e, pEs = [e] ∧ E0 = e := by
      split at hev
      · rename_i e
        refine ⟨e, rfl, ?_⟩
        simp only [pure, Except.pure, bind, Except.bind] at hev
        split at hev
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hev
          exact hev.2.2.2.2.symm
        · obtain ⟨fs, -, hev⟩ := (Except.bind_is_ok _ _ _).1 hev
          simp only [Except.ok.injEq, Prod.mk.injEq] at hev
          exact hev.2.2.2.2.symm
      · simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hev
        exact absurd hev nofun
    obtain ⟨e, rfl, rfl⟩ := hE0
    intro fn hfn
    generalize hc : Simplify.lambdaCarriers (symExecDeclProgram p) = c at hb
    have hdecl := fun d hd => withoutInline_decl (c := c) (p := p) (d := d) hd
    obtain ⟨hbm, hprog⟩ := buildEnv_mem (fun b md hm => by
      obtain ⟨d0, hd0, -, hne, -⟩ := hdecl _ hm
      exact hdt b md (hne b md rfl ▸ hd0)) hb
    unfold Program.eval at hpe
    rw [hprog] at hpe
    rcases eval_go_mem _ _ _ _ hpe (fun q md hm => by
        obtain ⟨d0, -, hne, -, -⟩ := hdecl _ hm
        exact hne q md rfl) _ (List.mem_singleton_self _) fn hfn with
      hfn | ⟨d, hd, f, hf, a, rfl⟩
    · obtain ⟨g, hg, rfl⟩ := Array.mem_map.1 (Lambda.FactoryG.ofArray_mem (hbm fn hfn))
      have hl : moreFns.toArray.toList.foldlM
          (fun (F : Lambda.Factory CoreLParams) fn => Lambda.FactoryG.tryPush F fn)
          Core.Factory = .ok factory := by
        rw [Array.foldlM_toList]; exact hfac
      rcases Lambda.FactoryG.mem_foldlM_tryPush _ _ _ hl g hg with hcore | hmore
      · exact .inl ((stripInline_core c hcore).symm ▸ hcore)
      · obtain ⟨a, ha⟩ := stripInlineFunc_attr c g.toFunc
        refine .inr ⟨g, a, ?_, .inl (Array.mem_toList_iff.1 hmore)⟩
        show { g with toFunc := Simplify.stripInlineFunc c g.toFunc } = _
        rw [ha]
    · obtain ⟨d0, hd0, -, -, hfs⟩ := hdecl d hd
      obtain ⟨f0, hf0, a0, rfl⟩ := hfs f hf
      exact .inr ⟨f0.toLFunc, a, rfl, .inr ⟨d0, hd0, f0, hf0, rfl⟩⟩
  · cases hE

/-- `UserFuncGround` does not read a function's attributes. -/
private theorem userFuncGround_attr {F : Lambda.Factory CoreLParams} {g : Lambda.LFunc CoreLParams}
    (a : Array Strata.DL.Util.FuncAttr) (h : UserFuncGround F g) :
    UserFuncGround F { g with attr := a } := h

/-- `LFuncWF` of a function without a concrete evaluator does not read its attributes. -/
private theorem lfuncWF_attr {g : Lambda.LFunc CoreLParams} (a : Array Strata.DL.Util.FuncAttr)
    (hce : g.concreteEval = none) (h : LFuncWF g) : LFuncWF { g with attr := a } where
  toFuncWF := ⟨h.arg_nodup, h.typeArgs_nodup, h.inputs_typevars_in_typeArgs,
    h.output_typevars_in_typeArgs, h.body_freevars, h.precond_freevars⟩
  constr_no_eval := h.constr_no_eval
  typeArgs_no_gen_prefix := h.typeArgs_no_gen_prefix
  concreteEval_argmatch := h.concreteEval_argmatch
  body_or_concreteEval := h.body_or_concreteEval
  concreteEval_eraseMetadata := h.concreteEval_eraseMetadata
  concreteEval_freeVars := h.concreteEval_freeVars
  shortCircuit_substFvars := fun _ _ hc => nomatch hce.symm.trans hc

/-- **The factory the symexec phase explores under meets `ExplorerFactoryOK`** for a program
    without datatype declarations, when every function of `moreFns` and every function the
    program declares is well formed (`LFuncWF`) and meets `UserFuncGround` in that factory:
    by `symExecDeclEnv_factory_mem`, each of its functions is one of `Core.Factory`'s or such a
    function up to its attributes. -/
theorem symExecDeclEnv_explorerFactoryOK {options : VerifyOptions} {p : Program}
    {moreFns : Lambda.Factory CoreLParams} {E : Env}
    (hE : symExecDeclEnv options p moreFns = some E)
    (hdt : ∀ b md, Decl.type (.data b) md ∉ p.decls)
    (hfns : ∀ g, (g ∈ moreFns.toArray ∨ ∃ d ∈ p.decls, ∃ f ∈ d.funcs, g = f.toLFunc) →
      LFuncWF g ∧ UserFuncGround E.exprEnv.config.factory g) :
    ExplorerFactoryOK E.exprEnv.config.factory := by
  have hmem := symExecDeclEnv_factory_mem hE hdt
  refine programFactory_explorerFactoryOK _ ⟨fun fn hfn => ?_⟩ fun fn hfn => ?_
  · rcases hmem fn hfn with hc | ⟨g, a, rfl, hg⟩
    · exact Core.WFFactory.toFactory_wf.lfuncs_wf fn hc
    · obtain ⟨hwf, hu⟩ := hfns g hg
      exact lfuncWF_attr a hu.1.1 hwf
  · rcases hmem fn hfn with hc | ⟨g, a, rfl, hg⟩
    · exact .inl hc
    · exact .inr (userFuncGround_attr a (hfns g hg).2)

/-- **`Core.Factory` meets `ExplorerFactoryOK`.** -/
theorem factory_explorerFactoryOK : ExplorerFactoryOK Core.Factory :=
  programFactory_explorerFactoryOK _ Core.WFFactory.toFactory_wf fun _ h => .inl h

/-- **The factory the symexec phase explores under meets `ExplorerFactoryOK` for a program that
    declares no function and no datatype**, run without extra functions: its functions are
    `Core.Factory`'s. -/
theorem symExecDeclEnv_explorerFactoryOK_of_noFuncs {options : VerifyOptions} {p : Program}
    {E : Env} (hE : symExecDeclEnv options p Lambda.FactoryG.default = some E)
    (hdt : ∀ b md, Decl.type (.data b) md ∉ p.decls) (hnf : ∀ d ∈ p.decls, d.funcs = []) :
    ExplorerFactoryOK E.exprEnv.config.factory := by
  refine symExecDeclEnv_explorerFactoryOK hE hdt fun g hg => ?_
  rcases hg with hd | ⟨d, hd, f, hf, -⟩
  · simp at hd
  · rw [hnf d hd] at hf
    cases hf

end

end Core.SymExec
