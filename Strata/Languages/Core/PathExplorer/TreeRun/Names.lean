/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.TreeRun.Step
public import Strata.Languages.Core.PathExplorerFresh
public import Strata.Languages.Core.SymExecTreeProps
public import Strata.Languages.Core.PathExplorer.OblRun
public import Strata.Languages.Core.PathExplorer.Triple
public import Strata.Languages.Core.Interpreter
public import Strata.Transform.DefInlineRewriteCorrect
import all Strata.Languages.Core.PathExplorer.TreeRun.Step
import all Strata.DL.Imperative.InterpreterConfig
import all Strata.DL.Imperative.Interpreter
import all Strata.Languages.Core.SymExec
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerCoverage
import all Strata.Languages.Core.PathExplorerComplete
import all Strata.Languages.Core.PathExplorerObligations
import all Strata.Languages.Core.PathExplorerFresh
import all Strata.Languages.Core.SymExecProps
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer.RefSimStructured
import all Strata.DL.Imperative.Stmt
import all Strata.Languages.Core.InterpreterEvalSound
import Strata.Languages.Core.PathExplorerProps
import Strata.DL.Imperative.StmtProps
import Strata.Util.StateMProps
import Strata.DL.Lambda.LExprWFProps
import Strata.Util.ListUtilsProps

/-! # What a path of the path explorer mentions

A path mentions only names it knows (`KnownNames`): a set `B` of names it starts with, the symbols
it drew (its choices) and the symbols of its definitions; each definition's value mentions only
those known before it (`PathIn`). The private logic `Fk`, the triple over `ForkM`
(`ForkM.Triple`) with `PathIn` as the invariant and the growth of the known names as the
relation, proves this for the effects, the commands and the guards. What the scoping needs of a
body's steps is `StepKnown`; the text conditions on commands are `cmdOKA`, `cmdAnn` and `cmdGT`.
-/

namespace Core.SymExec

open Imperative Lambda

/-! ## What a path mentions -/

/-- A set of names, each with the annotation of an occurrence. -/
public abbrev NameSet := CoreIdent × Option LMonoTy → Prop

/-- Every member of `n` is in `m`. -/
@[expose] public def NameSubset (n m : NameSet) : Prop := ∀ x, n x → m x

/-- The choice `c` records the symbol `e`, itself or inside a merge of choices. -/
public inductive ChoiceHas : Expression.Expr → Choice → Prop
  | sym {e : Expression.Expr} : ChoiceHas e (.sym e)
  | thenC {g : Expression.Expr} {ta tb : List Choice} {c : Choice} {e : Expression.Expr} :
      c ∈ ta → ChoiceHas e c → ChoiceHas e (.merge g ta tb)
  | elseC {g : Expression.Expr} {ta tb : List Choice} {c : Choice} {e : Expression.Expr} :
      c ∈ tb → ChoiceHas e c → ChoiceHas e (.merge g ta tb)

/-- The annotated names the symbols recorded in `chs` mention, those inside merges of choices
    included (`ChoiceHas`). -/
@[expose] public def ChVars (chs : List Choice) : NameSet :=
  fun x => ∃ e, (∃ c ∈ chs, ChoiceHas e c) ∧ x ∈ LExpr.freeVars e

/-- The annotated names the symbols of `defs` mention. -/
@[expose] public def DefVars (defs : List Def) : NameSet :=
  fun x => ∃ d ∈ defs, x ∈ LExpr.freeVars d.sym

/-- The annotated names a path with choices `chs` and definitions `defs` knows, from `B` on. -/
@[expose] public def KnownNames (B : NameSet) (chs : List Choice) (defs : List Def) : NameSet :=
  fun x => B x ∨ ChVars chs x ∨ DefVars defs x

/-- Every free-variable occurrence of `e`, with its annotation, is in `n`, and its name has the
    form of a symbol name. -/
@[expose] public def VarsIn (pre : String) (n : NameSet) (e : Expression.Expr) : Prop :=
  ∀ p ∈ LExpr.freeVars e, n p ∧ isSymName pre p.1 = true

/-- `VarsIn` for a larger set. -/
private theorem VarsIn.mono {pre : String} {n m : NameSet} {e : Expression.Expr}
    (h : VarsIn pre n e)
    (hnm : NameSubset n m) : VarsIn pre m e := fun p hp => ⟨hnm _ (h p hp).1, (h p hp).2⟩

/-- Each known name has one annotation, and it is a type. -/
@[expose] public def KnownFunctional (n : NameSet) : Prop :=
  (∀ x t t', n (x, t) → n (x, t') → t = t') ∧ ∀ p, n p → ∃ τ, p.2 = some τ ∧ τ.IsGround

/-- A type scheme whose monotype, if it has one, is ground. -/
@[expose] public def tyGroundScheme (ty : Expression.Ty) : Bool :=
  match ty.toMonoType? with
  | some τ => decide τ.IsGround
  | none => true

/-- `e` mentions no name with the prefix `pre`, annotates every free variable, has ground
    annotations (`DefInline.annGround`), and annotates its operators at instances of `F`'s
    functions (`opsInstantiated`). -/
@[expose] public def exprOKA (pre : String) (F : Lambda.Factory CoreLParams)
    (e : Expression.Expr) : Bool :=
  exprNoSym pre e && exprAnn e && DefInline.annGround e && opsInstantiated F e

/-- A guard is `exprOKA`, or nondeterministic. -/
@[expose] public def guardOKA (pre : String) (F : Lambda.Factory CoreLParams) :
    ExprOrNondet Expression → Bool
  | .det e => exprOKA pre F e
  | .nondet => true

/-- A command's expressions are `exprOKA`, and an `init` declares no name with the prefix, at a
    ground type. -/
@[expose] public def cmdOKA (pre : String) (F : Lambda.Factory CoreLParams) : Command → Bool
  | .cmd (.init x ty e _) => !isSymName pre x && guardOKA pre F e && tyGroundScheme ty
  | .cmd (.set _ e _) => guardOKA pre F e
  | .cmd (.assert _ e _) | .cmd (.check _ e _) | .cmd (.assume _ e _) | .cmd (.cover _ e _) =>
    exprOKA pre F e
  | .call _ _ _ _ => true

/-- A statement's own form is `cmdOKA` or `guardOKA`. -/
@[expose] public def stmtOKA (pre : String) (F : Lambda.Factory CoreLParams) : Statement → Bool
  | .cmd cmd => cmdOKA pre F cmd
  | .ite g _ _ _ => guardOKA pre F g
  | .loop g _ _ _ _ => guardOKA pre F g
  | _ => true

/-- Every statement of `ss`, nested ones included, is `stmtOKA`. -/
public abbrev BlockOKA (pre : String) (F : Lambda.Factory CoreLParams) (ss : List Statement) :
    Prop :=
  Block.allSubstmts (stmtOKA pre F) ss = true

/-- Each definition's value mentions only names known before it, and its symbol has the form
    of a symbol name. -/
@[expose] public def DefsIn (pre : String) (B : NameSet) (chs : List Choice) (defs : List Def) :
    Prop :=
  ∀ newer d older, defs = newer ++ d :: older →
    VarsIn pre (KnownNames B chs older) d.value ∧ ∀ p ∈ LExpr.freeVars d.sym,
        isSymName pre p.1 = true

/-- An obligation's path condition and condition mention only names it knows, and its
    definitions are `DefsIn`. -/
@[expose] public def OblIn (pre : String) (B : NameSet) (o : Obl) : Prop :=
  (∀ p ∈ o.pc, VarsIn pre (KnownNames B o.choices o.defs) p.2.1) ∧
    VarsIn pre (KnownNames B o.choices o.defs) o.cond ∧ DefsIn pre B o.choices o.defs

/-- The path condition of `st` mentions only names it knows, its obligations are `OblIn`, its
    definitions are `DefsIn`, and its memo records only its definitions (`MemoSound`). -/
public structure PathIn (pre : String) (B : NameSet) (st : PathState) : Prop where
  pc : ∀ p ∈ st.pc, VarsIn pre (KnownNames B st.choices st.defs) p.2.1
  segment : ∀ o ∈ st.segment, OblIn pre B o
  defs : DefsIn pre B st.choices st.defs
  memo : MemoSound st.memo st.defs
  kfun : KnownFunctional (KnownNames B st.choices st.defs)
  below : ∀ p, KnownNames B st.choices st.defs p → ∃ k < st.next, ∃ nm, p.1 = symIdent pre k nm
  types : ∀ (x : CoreIdent) (τ : LMonoTy), st.types[x]? = some τ → τ.IsGround
  defFv : ∀ d ∈ st.defs, ∃ m x ty, d.sym = .read m x (some ty)

/-- The names `st` knows. -/
public abbrev PathKnown (B : NameSet) (st : PathState) : NameSet := KnownNames B st.choices st.defs

/-- A path with no choices and no definitions knows only the names it starts from. -/
public theorem KnownNames.nil {B : NameSet} {p : CoreIdent × Option LMonoTy}
    (h : KnownNames B [] [] p) : B p := by
  rcases h with h | ⟨e, ⟨_, he, -⟩, -⟩ | ⟨d, hd, -⟩
  · exact h
  · cases he
  · cases hd

/-- A path state with no choices and no definitions knows only the names it starts from. -/
private theorem PathKnown.start {B : NameSet} {st : PathState} (hch : st.choices = [])
    (hdefs : st.defs = []) {p : CoreIdent × Option LMonoTy} (h : PathKnown B st p) : B p := by
  unfold PathKnown at h
  rw [hch, hdefs] at h
  exact KnownNames.nil h

/-- A path state with no path condition, obligations, choices or definitions, whose memo is
    sound and whose declared types are ground, is `PathIn` the names `B` it starts from, when
    they are `KnownFunctional` and below its counter. -/
public theorem PathIn.start {pre : String} {B : NameSet} {st : PathState} (hpc : st.pc = [])
    (hseg : st.segment = []) (hch : st.choices = []) (hdefs : st.defs = [])
    (hms : MemoSound st.memo st.defs) (hB : KnownFunctional B)
    (hBb : ∀ p, B p → ∃ k < st.next, ∃ nm, p.1 = symIdent pre k nm)
    (htypes : ∀ (y : CoreIdent) (τ : LMonoTy), st.types[y]? = some τ → τ.IsGround) :
    PathIn pre B st where
  pc p hp := by rw [hpc] at hp; cases hp
  segment o ho := by rw [hseg] at ho; cases ho
  defs newer d older he := by rw [hdefs] at he; cases newer <;> simp at he
  memo := hms
  kfun := ⟨fun x t t' h1 h2 => hB.1 x t t' (PathKnown.start hch hdefs h1)
      (PathKnown.start hch hdefs h2),
    fun p hp => hB.2 p (PathKnown.start hch hdefs hp)⟩
  below p hp := hBb p (PathKnown.start hch hdefs hp)
  types := htypes
  defFv d hd := by rw [hdefs] at hd; cases hd

/-- More choices keep `DefsIn`. -/
private theorem DefsIn.choices {pre : String} {B : NameSet} {chs chs' : List Choice}
    {defs : List Def} (h : DefsIn pre B chs defs) (hc : ∀ x ∈ chs, x ∈ chs') :
    DefsIn pre B chs' defs := fun newer d older he =>
  ⟨(h newer d older he).1.mono fun x hx => by
    rcases hx with hx | ⟨e, he, hv⟩ | hx
    · exact Or.inl hx
    · obtain ⟨c, hc', hce⟩ := he
      exact Or.inr (Or.inl ⟨e, ⟨c, hc _ hc', hce⟩, hv⟩)
    · exact Or.inr (Or.inr hx), (h newer d older he).2⟩

/-- Replacing subterms by symbols of definitions (`Replaced`) keeps `VarsIn` the known names
    when the definitions' symbols are known and have the form of symbol names. -/
private theorem Replaced.varsIn {pre : String} {n : NameSet} {defs : List Def}
    (hd : ∀ d ∈ defs, VarsIn pre n d.sym) {e e' : Expression.Expr} (h : Replaced defs e e') :
    VarsIn pre n e → VarsIn pre n e' := by
  induction h with
  | refl => exact id
  | sym _ hdef _ =>
    intro _
    obtain ⟨_, _, hi, -⟩ := hdef
    exact hd _ hi
  | app _ _ ihf iha =>
    intro he p hp
    simp only [LExpr.freeVars, List.mem_append] at hp
    rcases hp with hp | hp
    · exact ihf (fun q hq => he q (by simp [hq])) p hp
    · exact iha (fun q hq => he q (by simp [hq])) p hp
  | ite _ _ _ ihc iht ihf =>
    intro he p hp
    simp only [LExpr.freeVars, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · exact ihc (fun q hq => he q (by simp [hq])) p hp
    · exact iht (fun q hq => he q (by simp [hq])) p hp
    · exact ihf (fun q hq => he q (by simp [hq])) p hp
  | eq _ _ ihx ihy =>
    intro he p hp
    simp only [LExpr.freeVars, List.mem_append] at hp
    rcases hp with hp | hp
    · exact ihx (fun q hq => he q (by simp [hq])) p hp
    · exact ihy (fun q hq => he q (by simp [hq])) p hp

/-- The symbols of a path's definitions are known and have the form of symbol names. -/
private theorem PathIn.defSyms {pre : String} {B : NameSet} {st : PathState}
    (hs : PathIn pre B st) :
    ∀ d ∈ st.defs, VarsIn pre (PathKnown B st) d.sym := by
  intro d hd p hp
  obtain ⟨newer, older, he⟩ := List.mem_iff_append.1 hd
  exact ⟨Or.inr (Or.inr ⟨d, hd, hp⟩), (hs.defs newer d older he).2 p hp⟩

/-- The rewrite over a path's named values (`Memo.rewrite`) keeps a term `VarsIn` the names the
    path knows. -/
private theorem PathIn.rewrite {pre : String} {B : NameSet} {st : PathState} (hs : PathIn pre B st)
    {e : Expression.Expr} (he : VarsIn pre (PathKnown B st) e) :
    VarsIn pre (PathKnown B st) (st.memo.rewrite e) :=
  (Memo.rewrite_replaced hs.memo e).varsIn hs.defSyms he

section Known

variable {c : ExploreCfg} {B : NameSet}

/-- `NameSubset` is reflexive. -/
private theorem nsub_refl (n : NameSet) : NameSubset n n := fun _ h => h

/-- The outcome knows every name the start knows. -/
private def KGrows (B : NameSet) (st st' : PathState) : Prop := NameSubset (PathKnown B st)
    (PathKnown B st')

/-- `KGrows` is a preorder. -/
private instance : ForkM.PathPreorder (KGrows B) :=
  ⟨fun _ => nsub_refl _, fun h₁ h₂ x h => h₂ x (h₁ x h)⟩

/-- From every path state with `Pre` of its known names that is `PathIn`, every outcome of `x`
    is `PathIn`, knows every name the start knows, and its value satisfies `Q` at the outcome's
    known names: the triple `ForkM.Triple` with these as the invariant and the relation. -/
private abbrev Fk {α : Type} (c : ExploreCfg) (B : NameSet) (Pre : NameSet → Prop) (x : ForkM α)
    (Q : α → NameSet → Prop) : Prop :=
  ForkM.Triple c (PathIn c.pre B) (KGrows B) (fun st => Pre (PathKnown B st)) x
    (fun a st => Q a (PathKnown B st))

/-- A property of the known names that holds for every larger set. -/
private def MonoK (R : NameSet → Prop) : Prop :=
  ∀ n m, NameSubset n m → KnownFunctional m → R n → R m

/-- A monotone property of the known names that holds before holds after. -/
private theorem fk_frame {α : Type} {Pre R : NameSet → Prop} {Q : α → NameSet → Prop} {x : ForkM α}
    (hx : Fk c B Pre x Q) (hR : MonoK R) :
    Fk c B (fun n => Pre n ∧ R n) x (fun a n => Q a n ∧ R n) :=
  hx.frame (R := fun st => R (PathKnown B st)) fun _ _ h hi hr => hR _ _ hr hi.kfun h

end Known

/-! ### Stores and effects -/

/-- The store binds no symbol, and every value it holds is `VarsIn` the names `n`. -/
@[expose] public def StoreIn (pre : String) (n : NameSet) (σ : RStore Expression) : Prop :=
  ∀ x v, σ x = some v → isSymName pre x = false ∧ VarsIn pre n v

/-- `StoreIn` for a larger set. -/
private theorem StoreIn.mono {pre : String} {n m : NameSet} {σ : RStore Expression}
    (h : StoreIn pre n σ) (hnm : NameSubset n m) : StoreIn pre m σ :=
  fun x v hv => ⟨(h x v hv).1, (h x v hv).2.mono hnm⟩

/-- A store that binds no symbol and holds values that mention only symbols is idempotent. -/
private theorem storeIn_idempotent {pre : String} {n : NameSet} {σ : RStore Expression}
    (h : StoreIn pre n σ) : Env.Idempotent (T := CoreLParams) σ := by
  intro x v hv y hy
  cases hσy : σ y with
  | none => rfl
  | some w =>
    have h1 := (h y w hσy).1
    obtain ⟨t, ht⟩ := mem_getVars_iff.1 hy
    have h2 := ((h x v hv).2 (y, t) ht).2
    rw [h1] at h2; cases h2

/-- The one-entry type map. -/
private theorem find?_single (x z : CoreIdent) (s : LMonoTy) :
    Map.find? ([(x, s)] : Map CoreIdent LMonoTy) z = if x = z then some s else none := by
  simp [Map.find?]

/-- Evaluation steps keep a term annotated by `tm` when the store's terms are, under a factory
    meeting the conditions of evaluator soundness. -/
private theorem stepStar_annotated {F : Lambda.Factory CoreLParams} {σ : RStore Expression}
    {tm : Map CoreIdent LMonoTy} (hFS : Lambda.FactoryG.EvalSoundWFS F)
    (hA_env : ∀ z u, σ z = some u → fvars_annotated_by tm u) {a b : Expression.Expr}
    (h : Lambda.StepStar F σ a b) : fvars_annotated_by tm a → fvars_annotated_by tm b := by
  induction h with
  | refl => exact id
  | step _ _ _ hs _ ih =>
    exact fun h => ih (Step.fvars_annotated_preservedOn hs h hA_env (hFS.step tm).bodyAnnot
      (hFS.step tm).evalAnnot)

/-- For a factory meeting the conditions of evaluator soundness, `symEval` on a store `StoreIn
    pre n`, where `n` gives each name it knows one annotation, of an expression that mentions no
    name with the prefix `pre` and annotates every free variable, gives a value `VarsIn pre n`:
    every name of the value comes from a stored term, with the annotation it has there. -/
private theorem symEval_varsIn {cfg : ExploreCfg} {F : Lambda.Factory CoreLParams}
    (hF : Lambda.FactoryG.EvalSoundWF F) {n : NameSet} {σ : RStore Expression} {e v : Expression.Expr}
    (hσ : StoreIn cfg.pre n σ) (hk : KnownFunctional n) (heo : exprOKA cfg.pre F e = true)
    (h : symEval cfg F σ e = some v) : VarsIn cfg.pre n v := by
  obtain ⟨hfun, hann⟩ := hk
  simp only [exprOKA, Bool.and_eq_true] at heo
  obtain ⟨⟨⟨he, hea'⟩, -⟩, -⟩ := heo
  have hea : ∀ p ∈ LExpr.freeVars e, p.2.isSome = true := fun p hp =>
    List.all_eq_true.1 hea' p hp
  have hFS : Lambda.FactoryG.EvalSoundWFS F := hF
  have hWF : FactoryWF F := hFS.wf.choose_spec.factoryWF
  unfold symEval at h
  split at h
  · rename_i hall
    cases h
    intro ⟨x, ty⟩ hp
    have hx : x ∈ LExpr.LExpr.getVars (LExpr.eval cfg.simpFuel F σ e).fst :=
      mem_getVars_iff.2 ⟨ty, hp⟩
    rcases eval_getVars_origin (fun _ _ h => coreIdent_eq_of_name h) F σ cfg.simpFuel e hWF
        (storeIn_idempotent hσ) x hx with ⟨hye, hnone⟩ | ⟨y, w, _, hyw, hxw⟩
    · exfalso
      rw [getVars_eq_freeVars_idents] at hye
      obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hye
      have h1 := List.all_eq_true.1 hall p hp'
      have h2 := List.all_eq_true.1 he p hp'
      simp only [hnone, Option.isSome_none, Bool.or_false] at h1
      rw [h1] at h2; cases h2
    · obtain ⟨t', ht'⟩ := mem_getVars_iff.1 hxw
      obtain ⟨hn', hsym⟩ := (hσ y w hyw).2 (x, t') ht'
      obtain ⟨s', rfl, -⟩ := hann _ hn'
      let tm : Map CoreIdent LMonoTy := [(x, s')]
      have hA_env : ∀ z u, σ z = some u → fvars_annotated_by tm u := fun z u hu =>
        annotated_of_freeVars fun z' tz hz => by
          obtain ⟨hnz, -⟩ := (hσ z u hu).2 (z', tz) hz
          obtain ⟨s, rfl, -⟩ := hann _ hnz
          refine ⟨s, rfl, fun s'' hf => ?_⟩
          rw [find?_single] at hf
          split at hf
          · rename_i hxz
            subst hxz
            cases hf
            exact Option.some.inj (hfun _ _ _ hnz hn')
          · cases hf
      have hA_e : fvars_annotated_by tm e := annotated_of_freeVars fun z tz hz => by
        obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.1 (hea _ hz)
        refine ⟨s, rfl, fun s'' hf => ?_⟩
        rw [find?_single] at hf
        split at hf
        · rename_i hxz
          subst hxz
          have h2 := List.all_eq_true.1 he _ hz
          simp only [hsym, Bool.not_true, Bool.false_eq_true] at h2
        · cases hf
      obtain ⟨e', hsteps, herase⟩ := eval_StepStar F σ e _ cfg.simpFuel hWF rfl
      have hA' : fvars_annotated_by tm e' := stepStar_annotated hFS hA_env hsteps hA_e
      rw [← LExpr.freeVars_of_eraseMetadata_eq _ _ herase] at hp
      obtain ⟨s, rfl, hsx⟩ := freeVars_of_annotated hA' x ty hp
      have := hsx s' (by rw [find?_single]; simp)
      subst this
      exact ⟨hn', hsym⟩
  · cases h

/-- The names a path knows grow with its choices and definitions. -/
private theorem kn_mono {B : NameSet} {chs chs' : List Choice} {defs defs' : List Def}
    (hc : ∀ x ∈ chs, x ∈ chs') (hd : ∀ d ∈ defs, d ∈ defs') :
    NameSubset (KnownNames B chs defs) (KnownNames B chs' defs') := fun x hx => by
  rcases hx with hx | ⟨e, ⟨c, hcm, hce⟩, hv⟩ | ⟨d, hdm, hv⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl ⟨e, ⟨c, hc _ hcm, hce⟩, hv⟩)
  · exact Or.inr (Or.inr ⟨d, hd _ hdm, hv⟩)

section Known

variable {c : ExploreCfg} {B : NameSet}

/-- Adding the symbol at the counter to what a path knows keeps one annotation per name, with
    every name below the counter one past it. -/
private theorem kn_add {pre : String} {B : NameSet} {st : PathState} {n' : NameSet}
    (hs : PathIn pre B st)
    {name : String} {ty : LMonoTy} (hty : ty.IsGround)
    (hsub : ∀ p, n' p → KnownNames B st.choices st.defs p ∨ p = (symIdent pre st.next name,
        some ty)) :
    KnownFunctional n' ∧ ∀ p, n' p → ∃ k' < st.next + 1, ∃ nm, p.1 = symIdent pre k' nm := by
  have hold : ∀ x t, KnownNames B st.choices st.defs (x, t) → x ≠ symIdent pre st.next name := by
    intro x t h hx
    obtain ⟨k0, hk0, nm, he⟩ := hs.below _ h
    have := symIdent_index_inj _ _ _ _ _ (he.symm.trans hx)
    omega
  refine ⟨⟨fun x t t' h1 h2 => ?_, fun p hp => ?_⟩, fun p hp => ?_⟩
  · rcases hsub _ h1 with h1 | h1 <;> rcases hsub _ h2 with h2 | h2
    · exact hs.kfun.1 x t t' h1 h2
    · cases h2; exact absurd rfl (hold _ _ h1)
    · cases h1; exact absurd rfl (hold _ _ h2)
    · cases h1; cases h2; rfl
  · rcases hsub _ hp with h | rfl
    · exact hs.kfun.2 _ h
    · exact ⟨ty, rfl, hty⟩
  · rcases hsub _ hp with h | rfl
    · obtain ⟨k0, hk0, nm, he⟩ := hs.below _ h
      exact ⟨k0, by omega, nm, he⟩
    · exact ⟨st.next, Nat.lt_succ_self _, name, rfl⟩

/-- `choose` gives the symbol at the counter, which the path then knows. -/
private theorem fk_choose {Pre : NameSet → Prop} (hPre : MonoK Pre) (name : String)
    (F : Lambda.Factory CoreLParams) (σ : RStore Expression) (ty : Expression.Ty)
    (hty : ∀ n, Pre n → ∀ mty, ty.toMonoType? = some mty → mty.IsGround) :
    Fk c B Pre (@InterpEffects.choose Expression (symLang c) ForkM (forkEffects c name) F σ ty)
      (fun a n => (VarsIn c.pre n a ∧ ∃ k ty' nm, a = mkSym c.pre k ty' nm) ∧ Pre n) := by
  refine ForkM.Triple.choose _ _ _ _ fun st hp hs mty hmty => ?_
  have hsub : NameSubset (PathKnown B st) (KnownNames B (.sym
      (mkSym c.pre st.next mty name) :: st.choices)
      st.defs) := kn_mono (fun _ h => List.mem_cons_of_mem _ h) fun _ h => h
  obtain ⟨hkf, hbel⟩ := kn_add (n' := KnownNames B (.sym
      (mkSym c.pre st.next mty name) :: st.choices)
    st.defs) (name := name) (ty := mty) hs (hty _ hp mty hmty) fun p hp => by
      rcases hp with hp | ⟨e, he, hv⟩ | hp
      · exact Or.inl (Or.inl hp)
      · obtain ⟨c1, hc1, hce⟩ := he
        rcases List.mem_cons.1 hc1 with rfl | hc1
        · cases hce
          simp only [mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton] at hv
          exact Or.inr hv
        · exact Or.inl (Or.inr (Or.inl ⟨e, ⟨c1, hc1, hce⟩, hv⟩))
      · exact Or.inl (Or.inr (Or.inr hp))
  refine ⟨⟨fun p hp => (hs.pc p hp).mono hsub, hs.segment,
    hs.defs.choices fun _ h => List.mem_cons_of_mem _ h, hs.memo, hkf, hbel, hs.types,
    hs.defFv⟩, hsub, ⟨fun p hp' => ?_, st.next, mty, name, rfl⟩, hPre _ _ hsub hkf hp⟩
  simp only [mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton] at hp'
  subst hp'
  exact ⟨Or.inr (Or.inl ⟨_, ⟨_, List.mem_cons_self .., .sym⟩, by simp [mkSym_eq]⟩),
    isSymName_symIdent _ _ _⟩

/-- The condition of an event mentions no name with the symbol prefix, and is evaluated on a
    store `StoreIn` the names `n` under a well-formed factory. -/
private def ArgIn (c : ExploreCfg) (n : NameSet)
    (arg : REventArg Expression (Lambda.Factory CoreLParams)) : Prop :=
  StoreIn c.pre n arg.store ∧ exprOKA c.pre arg.factory arg.expr = true ∧
    Lambda.FactoryG.EvalSoundWF arg.factory ∧ KnownFunctional n

/-- `evalCond` gives a value the path knows. -/
private theorem fk_evalCond {Pre : NameSet → Prop}
    (arg : REventArg Expression (Lambda.Factory CoreLParams))
    (harg : ∀ n, Pre n → ArgIn c n arg) :
    Fk c B Pre (evalCond arg) (fun v n => VarsIn c.pre n v ∧ Pre n) :=
  ForkM.Triple.evalCond _ fun _ hp _ _ hv =>
    have ⟨h1, h2, h3, h4⟩ := harg _ hp
    ⟨symEval_varsIn h3 h1 h4 h2 hv, hp⟩

/-- `assumeCond` of a known condition keeps the path condition known. -/
private theorem fk_assumeCond {R : NameSet → Prop} (l : String) (v : Expression.Expr)
    (md : MetaData Expression) :
    Fk c B (fun n => VarsIn c.pre n v ∧ R n) (assumeCond l v md) (fun _ n => R n) :=
  ForkM.Triple.assumeCond _ _ _ (fun _ hp _ => hp.2) fun _ hp hs =>
    ⟨⟨fun p hp' => by
      rcases List.mem_cons.1 hp' with rfl | hp'
      · exact hs.rewrite hp.1
      · exact hs.pc p hp', hs.segment, hs.defs, hs.memo, hs.kfun, hs.below, hs.types,
      hs.defFv⟩, nsub_refl _, hp.2⟩

/-- `record` of a known condition records an obligation that is `OblIn`. -/
private theorem fk_record {R : NameSet → Prop} (k : OblKind)
    (arg : REventArg Expression (Lambda.Factory CoreLParams)) (v : Expression.Expr) :
    Fk c B (fun n => VarsIn c.pre n v ∧ R n) (record k arg v) (fun _ n => R n) :=
  ForkM.Triple.record _ _ _ fun _ hp hs o hpc hc hch hd =>
    ⟨⟨hs.pc, fun ob hob => by
      rcases List.mem_cons.1 hob with rfl | hob
      · rw [OblIn, hpc, hc, hch, hd]; exact ⟨hs.pc, hp.1, hs.defs⟩
      · exact hs.segment ob hob, hs.defs, hs.memo, hs.kfun, hs.below, hs.types, hs.defFv⟩,
      nsub_refl _, hp.2⟩

/-- `emit` keeps `Pre` when the event's argument is `ArgIn`. -/
private theorem fk_emit {Pre : NameSet → Prop} (name : String)
    (ev : @IEvent Expression (symLang c)) (harg : ∀ n, Pre n → ArgIn c n (evArg ev)) :
    Fk c B Pre (@InterpEffects.emit Expression (symLang c) ForkM (forkEffects c name) ev)
      (fun _ => Pre) := by
  cases ev with
  | assume arg => exact (fk_evalCond arg harg).bind fun v => fk_assumeCond _ v _
  | assert arg | check arg => exact (fk_evalCond arg harg).bind fun v => fk_record _ arg v
  | cover arg => exact (fk_evalCond arg harg).bind fun v => fk_record _ arg v

/-- The literal `false` has no free variable. -/
private theorem freeVars_core_false : LExpr.freeVars Core.false = [] := by
  simp [Core.false, LExpr.boolConst]

/-- The literal `true` has no free variable. -/
private theorem freeVars_core_true : LExpr.freeVars Core.true = [] := by
  simp [Core.true, LExpr.boolConst]

/-- `negate g` has the free variables of `g`. -/
private theorem varsIn_negate {pre : String} {n : NameSet} {g : Expression.Expr}
    (h : VarsIn pre n g) : VarsIn pre n (negate g) := by
  intro p hp
  simp only [negate, LExpr.freeVars, freeVars_core_false, freeVars_core_true, List.append_nil] at hp
  exact h p hp

/-- `branch` on a known guard keeps the path condition known. -/
private theorem fk_branch {Pre : NameSet → Prop} (F : Lambda.Factory CoreLParams)
    (σ : RStore Expression) (g : Expression.Expr) (hg : ∀ n, Pre n → VarsIn c.pre n g) :
    Fk c B Pre (@InterpEffects.branch Expression (symLang c) ForkM (forkEffects c) _ F σ g)
      (fun _ => Pre) :=
  ForkM.Triple.branch _ _ _ (fun _ hp _ _ => hp) fun st hp hs _ e _ he => by
    have hg' : VarsIn c.pre (PathKnown B st) e := by
      rcases he with rfl | rfl
      · exact hs.rewrite (hg _ hp)
      · exact varsIn_negate (hs.rewrite (hg _ hp))
    exact ⟨⟨fun p hp' => by
      rcases List.mem_cons.1 hp' with rfl | hp'
      · exact hg'
      · exact hs.pc p hp', hs.segment, hs.defs, hs.memo, hs.kfun, hs.below, hs.types,
      hs.defFv⟩, nsub_refl _, hp⟩

/-- Naming a known value `v` (`nameValue`) gives `v`, a symbol of a definition of the path, or
    the symbol at the counter, defined as `v`, which the path then knows. -/
private theorem fk_nameValue {Pre : NameSet → Prop} (hPre : MonoK Pre) (x : CoreIdent)
    (v : Expression.Expr) (F : Lambda.Factory CoreLParams) :
    Fk c B (fun n => Pre n ∧ VarsIn c.pre n v ∧ v.AnnGround ∧ OpsConsistent F v) (nameValue x v)
      (fun a n => (VarsIn c.pre n a ∧ a.AnnGround ∧ OpsConsistent F a) ∧ Pre n) := by
  refine ForkM.Triple.nameValue x v (fun _ hp _ => ⟨hp.2, hp.1⟩)
    (fun st _ t hp hs _ hf => ?_) fun st ty hp hs hty _ => ?_
  · obtain ⟨_, i, hi, -⟩ := hs.memo.find? hf
    obtain ⟨m, y, ty, ht⟩ := hs.defFv _ hi
    refine ⟨⟨hs.defSyms _ hi, ?_⟩, hp.1⟩
    simp only at ht
    subst ht
    exact ⟨trivial, trivial⟩
  · let d : Def := { sym := mkSym c.pre st.next ty x.name, value := v, idx := st.next }
    have hsub : NameSubset (PathKnown B st) (KnownNames B st.choices (d :: st.defs)) :=
      kn_mono (fun _ h => h) fun _ h => List.mem_cons_of_mem _ h
    have hsym : VarsIn c.pre (KnownNames B st.choices (d :: st.defs))
        (mkSym c.pre st.next ty x.name) := by
      intro p hp'
      simp only [mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton] at hp'
      subst hp'
      exact ⟨Or.inr (Or.inr ⟨d, List.mem_cons_self .., by
        simp [d, mkSym_eq]⟩), isSymName_symIdent _ _ _⟩
    obtain ⟨hkf, hbel⟩ := kn_add (n' := KnownNames B st.choices (d :: st.defs)) (name := x.name)
      (ty := ty) hs (hs.types _ _ hty) fun p hp => by
        rcases hp with hp | hp | ⟨d', hd', hv⟩
        · exact Or.inl (Or.inl hp)
        · exact Or.inl (Or.inr (Or.inl hp))
        · rcases List.mem_cons.1 hd' with rfl | hd'
          · simp only [d, mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton] at hv
            exact Or.inr hv
          · exact Or.inl (Or.inr (Or.inr ⟨d', hd', hv⟩))
    refine ⟨⟨fun p hp' => (hs.pc p hp').mono hsub, hs.segment, fun newer d' older he => ?_,
      (hs.memo.mono fun d hd => List.mem_cons_of_mem _ hd).insert ⟨_, List.mem_cons_self⟩,
      hkf, hbel, hs.types, fun d' hd' => ?_⟩, hsub, ⟨hsym, trivial, trivial⟩,
      hPre _ _ hsub hkf hp.1⟩
    · cases newer with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨hp.2.1, fun p hp' => ?_⟩
        simp only [mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton] at hp'
        subst hp'
        exact isSymName_symIdent _ _ _
      | cons d0 newer =>
        simp only [List.cons_append, List.cons.injEq] at he
        exact hs.defs newer d' older he.2
    · rcases List.mem_cons.1 hd' with rfl | hd'
      · exact ⟨_, _, _, rfl⟩
      · exact hs.defFv d' hd'

/-! ### Commands and statements -/

/-- Every term the store holds has ground annotations and operators annotated consistently with
    `F` (`OpsConsistent`). -/
@[expose] public def StoreValsGround (F : Lambda.Factory CoreLParams) (σ : RStore Expression) :
    Prop :=
  ∀ x u, σ x = some u → u.AnnGround ∧ OpsConsistent F u

/-- The environment's store is `StoreIn pre n` with terms `StoreValsGround`, its factory is `F`,
    which meets `ExplorerFactoryOK`, and `n` gives each name one ground annotation. -/
@[expose] public def EnvIn (c : ExploreCfg) (F : Lambda.Factory CoreLParams) (n : NameSet)
    (ρ : @IEnv Expression (symLang c)) : Prop :=
  StoreIn c.pre n (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) ρ)) ∧
    ExplorerFactoryOK F ∧ KnownFunctional n ∧ @IEnv.factory _ (symLang c) ρ = F ∧
    StoreValsGround F (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) ρ))

/-- An environment's factory meets the conditions of evaluator soundness. -/
theorem EnvIn.sound {n : NameSet} {ρ : @IEnv Expression (symLang c)} (h : EnvIn c F n ρ) :
    Lambda.FactoryG.EvalSoundWF (@IEnv.factory _ (symLang c) ρ) := h.2.2.2.1 ▸ h.2.1.sound

/-- `EnvIn` holds for every larger set that gives each name one annotation. -/
theorem EnvIn.mono {n m : NameSet} {ρ : @IEnv Expression (symLang c)} (h : EnvIn c F n ρ)
    (hnm : NameSubset n m) (hm : KnownFunctional m) : EnvIn c F m ρ :=
  ⟨h.1.mono hnm, h.2.1, hm, h.2.2.2⟩

/-- Binding a name to a term with ground, consistent annotations keeps `StoreValsGround`. -/
private theorem valsG_update {F : Lambda.Factory CoreLParams} {σ : RStore Expression}
    {x : CoreIdent} {v : Expression.Expr} (hσ : StoreValsGround F σ)
    (hv : v.AnnGround ∧ OpsConsistent F v) :
    StoreValsGround F (RStore.update σ x v) := by
  intro y w hy
  unfold RStore.update at hy
  split at hy
  · cases hy; exact hv
  · exact hσ y w hy

/-- Evaluation steps keep a term consistently operator-annotated when the store's terms are,
    under a factory meeting the conditions of evaluator soundness. -/
private theorem stepStar_ops {F : Lambda.Factory CoreLParams} {σ : RStore Expression}
    (hFS : Lambda.FactoryG.EvalSoundWFS F) (hσ : ∀ z u, σ z = some u → OpsConsistent F u)
    {a b : Expression.Expr} (h : Lambda.StepStar F σ a b) : OpsConsistent F a →
    OpsConsistent F b := by
  induction h with
  | refl => exact id
  | step _ _ _ hs _ ih =>
    exact fun h => ih (Step.OpsConsistent_preservedOn hs h hσ (hFS.step []).bodyOps
      (hFS.step []).evalOps)

/-- `symEval` of a term with ground, consistent annotations, on a store `StoreValsGround`, under a
    factory meeting `ExplorerFactoryOK`, gives a term with ground, consistent annotations. -/
private theorem symEval_vals {cfg : ExploreCfg} {F : Lambda.Factory CoreLParams}
    (hF : ExplorerFactoryOK F) {σ : RStore Expression} {e v : Expression.Expr}
    (hσ : StoreValsGround F σ) (he : e.AnnGround) (hops : OpsConsistent F e)
    (h : symEval cfg F σ e = some v) : v.AnnGround ∧ OpsConsistent F v := by
  refine ⟨symEval_annGround hF (fun x u hu => (hσ x u hu).1) (fun x u hu => (hσ x u hu).2) he
    hops h, ?_⟩
  have hFS : Lambda.FactoryG.EvalSoundWFS F := hF.sound
  have hv : v = (LExpr.eval cfg.simpFuel F σ e).fst := by
    unfold symEval at h
    split at h
    · exact (Option.some.inj h).symm
    · cases h
  obtain ⟨e', hsteps, herase⟩ := eval_StepStar F σ e _ cfg.simpFuel hF.wf hv
  exact opsConsistent_of_erase herase
    (stepStar_ops hFS (fun x u hu => (hσ x u hu).2) hsteps hops)

/-- A term known to a set giving each name one ground annotation, with ground annotations, has
    a ground type, if any (`InterpLang.typeOf`). -/
private theorem typeOf_ground {pre : String} {n : NameSet}
    (hk : KnownFunctional n) {F : Lambda.Factory CoreLParams}
    {u : Expression.Expr} (hu : VarsIn pre n u) (hg : u.AnnGround) {ty : Expression.Ty}
    (h : InterpLang.typeOf (P := Expression) F u = some ty) :
    ∀ mty, ty.toMonoType? = some mty → mty.IsGround := by
  intro mty hm
  simp only [InterpLang.typeOf, Option.map_eq_some_iff] at h
  obtain ⟨τ, hτ, rfl⟩ := h
  simp only [LTy.toMonoType?, Option.some.injEq] at hm
  subst hm
  have h1 : u.typeCheck [] = some τ := by
    unfold LExpr.typeCheckWith at hτ
    split at hτ <;> simp_all
  exact (LExpr.typeCheck_to_HasTypeA h1).isGround (fun _ h => by cases h) hg fun x ty hx => by
    obtain ⟨τ', h', hg'⟩ := hk.2 _ (hu _ hx).1
    cases h'
    exact hg'

/-- Binding a name that is not a symbol to a value known keeps `StoreIn`. -/
private theorem storeIn_update {pre : String} {n : NameSet} {σ : RStore Expression}
    {x : CoreIdent} {v : Expression.Expr} (hσ : StoreIn pre n σ)
    (hx : isSymName pre x = false) (hv : VarsIn pre n v) :
    StoreIn pre n (RStore.update σ x v) := by
  intro y w hy
  unfold RStore.update at hy
  split at hy
  · rename_i h; subst h; cases hy; exact ⟨hx, hv⟩
  · exact hσ y w hy

/-- An `exprOKA` term has ground annotations and operators annotated consistently with `F`. -/
private theorem exprOKA_vals {pre : String} {F : Lambda.Factory CoreLParams}
    {e : Expression.Expr} (h : exprOKA pre F e = true) : e.AnnGround ∧ OpsConsistent F e := by
  simp only [exprOKA, Bool.and_eq_true] at h
  exact ⟨DefInline.annGround_ground h.1.2, opsConsistent_of_opsInstantiated h.2⟩

/-- A `tyGroundScheme` type scheme's monotype is ground. -/
private theorem tyG_ground {ty : Expression.Ty} (h : tyGroundScheme ty = true) :
    ∀ mty, ty.toMonoType? = some mty → mty.IsGround := by
  intro mty hm
  simp only [tyGroundScheme, hm, decide_eq_true_eq] at h
  exact h

/-- `symEval` of an `exprOKA` term on an `EnvIn` environment gives a known term with ground,
    consistent annotations. -/
private theorem symEval_ok {n : NameSet} {env : @IEnv Expression
    (symLang c)} {e v : Expression.Expr}
    (hn : EnvIn c F n env) (he : exprOKA c.pre F e = true)
    (hv : symEval c (@IEnv.factory _ (symLang c) env)
      (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)) e = some v) :
    VarsIn c.pre n v ∧ v.AnnGround ∧ OpsConsistent F v := by
  rw [hn.2.2.2.1] at hv
  have hg := exprOKA_vals he
  exact ⟨symEval_varsIn hn.2.1.sound hn.1 hn.2.2.1 he hv,
    symEval_vals hn.2.1 hn.2.2.2.2 hg.1 hg.2 hv⟩

/-- One base command keeps the store `StoreIn` the names the path knows, with terms
    `StoreValsGround`. -/
private theorem fk_stepBase (fuel : Nat) (env : @IEnv Expression (symLang c))
    (base : Imperative.Cmd Expression) (hb : cmdOKA c.pre F (.cmd base) = true) :
    Fk c B (fun n => EnvIn c F n env) (stepBase c fuel env base)
      (fun σ' n => StoreIn c.pre n (@IStore.get Expression (symLang c) _ σ') ∧
        StoreValsGround F (@IStore.get Expression (symLang c) _ σ') ∧ EnvIn c F n env) := by
  letI := symLang c
  have hmono : MonoK (fun n => EnvIn c F n env) := fun _ _ h hk hn => hn.mono h hk
  have hupd : ∀ n (x : CoreIdent) (v : Expression.Expr), EnvIn c F n env →
      isSymName c.pre x = false → VarsIn c.pre n v → v.AnnGround ∧ OpsConsistent F v →
      StoreIn c.pre n (env.store.update x v).get ∧ StoreValsGround F (env.store.update x v).get ∧
        EnvIn c F n env := fun n x v hn hx hv hg =>
    ⟨by rw [IStore.get_update]; exact storeIn_update hn.1 hx hv,
      by rw [IStore.get_update]; exact valsG_update hn.2.2.2.2 hg, hn⟩
  have hsym : ∀ a : Expression.Expr, (∃ k ty' nm, a = mkSym c.pre k ty' nm) →
      a.AnnGround ∧ OpsConsistent F a := by
    rintro a ⟨k, ty', nm, rfl⟩
    exact ⟨trivial, trivial⟩
  letI := forkEffects c (havocName base)
  have hstore : Fk c B (fun n => EnvIn c F n env)
      (stepBaseCmdStore (m := ForkM) fuel env.factory env.store base)
      (fun σ' n => StoreIn c.pre n (@IStore.get Expression (symLang c) _ σ') ∧
        StoreValsGround F (@IStore.get Expression (symLang c) _ σ') ∧ EnvIn c F n env) := by
    unfold stepBaseCmdStore
    cases base with
    | init name ty e md =>
      simp only [cmdOKA, Bool.and_eq_true, Bool.not_eq_true'] at hb
      cases e with
      | det e =>
        simp only [guardOKA] at hb
        dsimp only [InterpMeter.evalE_unmetered]
        split
        · exact ForkM.Triple.throw _
        · split
          · exact ForkM.Triple.throw _
          · rename_i v hv
            split
            · exact ForkM.Triple.pure _ fun n hn =>
                hupd _ name v hn hb.1.1 (symEval_ok hn hb.1.2 hv).1 (symEval_ok hn hb.1.2 hv).2
            · exact ForkM.Triple.throw _
      | nondet =>
        dsimp only
        split
        · exact ForkM.Triple.throw _
        · exact ForkM.Triple.bind (fk_choose hmono _ _ _ _ fun _ _ => tyG_ground hb.2) fun v =>
            ForkM.Triple.pure _ fun n hn => hupd _ name v hn.2 hb.1.1 hn.1.1 (hsym v hn.1.2)
    | set name e md =>
      simp only [cmdOKA] at hb
      cases e with
      | det e =>
        simp only [guardOKA] at hb
        dsimp only [InterpMeter.evalE_unmetered]
        split
        · exact ForkM.Triple.throw _
        · rename_i old hold
          split
          · exact ForkM.Triple.throw _
          · rename_i v hv
            split
            · exact ForkM.Triple.pure _ fun n hn =>
                hupd _ name v hn (hn.1 name old hold).1 (symEval_ok hn hb hv).1
                  (symEval_ok hn hb hv).2
            · exact ForkM.Triple.throw _
      | nondet =>
        dsimp only
        split
        · exact ForkM.Triple.throw _
        · rename_i old hold
          split
          · exact ForkM.Triple.throw _
          · rename_i ty hty
            refine ForkM.Triple.bind (fk_choose hmono _ _ _ _ fun n hn =>
              typeOf_ground hn.2.2.1 (hn.1 name old hold).2 (hn.2.2.2.2 name old hold).1 hty)
              fun v => ?_
            split
            · exact ForkM.Triple.pure _ fun n hn =>
                hupd _ name v hn.2 (hn.2.1 name old hold).1 hn.1.1 (hsym v hn.1.2)
            · exact ForkM.Triple.throw _
    | assert l e md | check l e md | assume l e md | cover l e md =>
      simp only [cmdOKA] at hb
      dsimp only
      refine ForkM.Triple.bind
        (ForkM.Triple.forM _ _ fun ev hev =>
          fk_emit (B := B) (Pre := fun n => EnvIn c F n env) _ ev fun n hn => ?_) fun _ =>
          ForkM.Triple.pure _ fun n hn => ⟨hn.1, hn.2.2.2.2, hn⟩
      simp only [Cmd.rEmittedEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl <;> exact ⟨hn.1, hn.2.2.2.1 ▸ hb, hn.sound, hn.2.2.1⟩
  have hmono2 : ∀ σ' : @IStore Expression (symLang c), MonoK (fun n =>
      StoreIn c.pre n (@IStore.get Expression (symLang c) _ σ') ∧
        StoreValsGround F (@IStore.get Expression (symLang c) _ σ') ∧ EnvIn c F n env) :=
    fun _ _ _ h hk hn => ⟨hn.1.mono h, hn.2.1, hn.2.2.mono h hk⟩
  unfold stepBase
  refine ForkM.Triple.bind hstore fun σ' => ?_
  dsimp only
  split
  · rename_i x _
    split
    · rename_i v hv
      refine ForkM.Triple.bind (ForkM.Triple.conseq (fk_nameValue (hmono2 σ') x v F)
        (fun n hn => ⟨hn, (hn.1 x v hv).2, hn.2.1 x v hv⟩) (fun _ _ h => h)) fun t => ?_
      exact ForkM.Triple.pure _ fun n hn => ⟨by
        rw [IStore.get_update]
        exact storeIn_update hn.2.1 (hn.2.1 x v hv).1 hn.1.1, by
        rw [IStore.get_update]
        exact valsG_update hn.2.2.1 hn.1.2, hn.2.2.2⟩
    · exact ForkM.Triple.pure _ fun _ hn => hn
  · exact ForkM.Triple.pure _ fun _ hn => hn

/-- A command step of `symStepCmd` ends at a terminal configuration with the store below the
    counter. -/
private theorem fk_symStepCmd (fuel : Nat) (env : @IEnv Expression (symLang c)) (cmd : Command)
    (hc : cmdOKA c.pre F cmd = true) :
    Fk c B (fun n => EnvIn c F n env) (symStepCmd c fuel env cmd)
      (fun k n => ∃ σ', k = @IConfig.terminal Expression (symLang c) Command
          (@IEnv.mk _ (symLang c) σ' (@IEnv.factory _ (symLang c) env)) ∧
        EnvIn c F n (@IEnv.mk _ (symLang c) σ' (@IEnv.factory _ (symLang c) env))) := by
  letI := symLang c
  cases cmd with
  | call _ _ _ => exact ForkM.Triple.throw _
  | cmd base =>
    show Fk c B _ (stepBase c fuel env base >>= fun store => pure _) _
    exact ForkM.Triple.bind (fk_stepBase fuel env base hc) fun σ' =>
      ForkM.Triple.pure _ fun n hn => ⟨σ', rfl, hn.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1,
          hn.2.1⟩

/-- Resolving a guard that mentions no symbol name, on a store known, keeps a
    monotone precondition. -/
private theorem fk_resolveGuard {Pre : NameSet → Prop} (hPre : MonoK Pre) (fuel : Nat)
    (env : @IEnv Expression (symLang c)) (g : ExprOrNondet Expression)
    (hg : guardOKA c.pre F g = true) (hPE : ∀ n, Pre n → EnvIn c F n env) :
    Fk c B Pre (@resolveGuard Expression ForkM _ _ (symLang c) _ (forkEffects c) _ _ fuel env g)
      (fun _ => Pre) := by
  cases g with
  | det e =>
    simp only [guardOKA] at hg
    unfold resolveGuard
    dsimp only [InterpMeter.evalE_unmetered]
    split
    · rename_i v hv
      split
      · exact ForkM.Triple.pure _ fun _ h => h
      · exact ForkM.Triple.pure _ fun _ h => h
      · exact fk_branch _ _ _ fun n hn => (symEval_ok (hPE n hn) hg hv).1
    · exact ForkM.Triple.throw _
  | nondet =>
    unfold resolveGuard
    dsimp only
    refine ForkM.Triple.bind (fk_choose hPre _ _ _ _ fun _ _ mty h => by
      cases h; decide) fun v => ?_
    split
    · exact ForkM.Triple.pure _ fun _ h => h.2
    · exact ForkM.Triple.pure _ fun _ h => h.2
    · exact ForkM.Triple.throw _

end Known

/-! ## What the scoping needs of a body's steps -/

/-- What the scoping needs of what a body's steps know, for a property `In` of a configuration
    by a factory and a set of names: from a configuration `In` the names a `PathIn` path state
    knows, every outcome of a step from the step input at a seed at least the counter is
    `PathIn`, and a continuing outcome's configuration is `In` the names the outcome knows. -/
@[expose] public def StepKnown {scfg : ExploreCfg} {C : Type} (sh : ProcBodyShape scfg C)
    (In : Lambda.Factory CoreLParams → NameSet → C → Prop) : Prop :=
  ∀ (F : Lambda.Factory CoreLParams) (B : NameSet) fuel (k : C) (st : PathState) seed,
    st.next ≤ seed → In F (PathKnown B st) k → PathIn scfg.pre B st →
    ∀ o ∈ sh.step fuel k scfg (stepInput sh k st seed),
      PathIn scfg.pre B o.2 ∧ ∀ k', o.1 = .ok k' → In F (PathKnown B o.2) k'

/-- The step input of a `PathIn` path state at a seed at least its counter is `PathIn`, when
    its declared types are ground. -/
private theorem PathIn.stepInput {scfg : ExploreCfg} {C : Type} {sh : ProcBodyShape scfg C}
    {B : NameSet} {k : C} {st : PathState} {seed : Nat} (hs : PathIn scfg.pre B st)
    (hseed : st.next ≤ seed)
    (ht : ∀ (y : CoreIdent) (τ : LMonoTy), (stepInput sh k st seed).types[y]? = some τ →
      τ.IsGround) :
    PathIn scfg.pre B (stepInput sh k st seed) :=
  ⟨hs.pc, (fun _ h => by cases h), hs.defs, hs.memo, hs.kfun,
    fun p hp => (hs.below p hp).imp fun k ⟨hk, h⟩ => ⟨Nat.lt_of_lt_of_le hk hseed, h⟩, ht,
    hs.defFv⟩

/-! ## The text of a command -/

/-- A command's expressions annotate every free variable. -/
@[expose] public def cmdAnn : Command → Bool
  | .cmd (.init _ _ (.det e) _) | .cmd (.set _ (.det e) _) => exprAnn e
  | .cmd (.init _ _ .nondet _) | .cmd (.set _ .nondet _) => true
  | .cmd (.assert _ e _) | .cmd (.check _ e _) | .cmd (.assume _ e _) | .cmd (.cover _ e _) =>
    exprAnn e
  | .call _ _ _ _ => true

/-- `e` has ground annotations and annotates its operators at instances of `F`'s functions. -/
@[expose] public def exprGT (F : Lambda.Factory CoreLParams) (e : Expression.Expr) : Bool :=
  DefInline.annGround e && opsInstantiated F e

/-- A command's expressions are `exprGT`, and an `init` declares a ground type. -/
@[expose] public def cmdGT (F : Lambda.Factory CoreLParams) : Command → Bool
  | .cmd (.init _ ty (.det e) _) => exprGT F e && tyGroundScheme ty
  | .cmd (.init _ ty .nondet _) => tyGroundScheme ty
  | .cmd (.set _ (.det e) _) => exprGT F e
  | .cmd (.set _ .nondet _) => true
  | .cmd (.assert _ e _) | .cmd (.check _ e _) | .cmd (.assume _ e _) | .cmd (.cover _ e _) =>
    exprGT F e
  | .call _ _ _ _ => true

end Core.SymExec
