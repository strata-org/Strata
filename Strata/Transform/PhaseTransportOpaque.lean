/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.PhaseTransportTransfer
public import Strata.Transform.GenOpaqueTypeParams
public import Strata.Transform.CoreTransformProps
import all Strata.Transform.GenOpaqueTypeParams
import all Strata.Transform.CloseLemmaTypeVars
import all Strata.Languages.Core.PipelinePhase
import all Strata.Languages.Core.NameSets
import Strata.DL.Lambda.LExprEvalFuelProps
import Strata.Util.ListMapProps
import all Strata.Util.ListMap
import all Strata.Languages.Core.Program

/-! # Replacing type parameters by opaque types keeps the precondition of the bracketed CFG
contract triple

The pass substitutes types in a procedure (`GenOpaqueTypeParams.substProc`), which keeps the
names of its parameters, the variables of its contract and its CFG labels, and adds type
declarations and lemmas, so it keeps `Core.Transport.BracketPre` of every procedure
(`Core.Transport.genOpaqueTypeParams_keeps_bracketPre`).

Key theorems: `Core.Transport.substProc_bracketPre`,
`Core.Transport.genOpaqueTypeParams_keeps_bracketPre`. -/

namespace Core
namespace Transport

open Lambda Imperative PassiveVC Transform

public section

/-- A left fold whose every step, from an accumulator satisfying `I`, returns one satisfying `I`
    returns an accumulator satisfying `I`. -/
private theorem Post.foldlM {α β : Type} {f : β → α → CoreTransformM β} (I : β → Prop) :
    ∀ (xs : List α), (∀ b, ∀ x ∈ xs, I b → Post (f b x) I) → ∀ b, I b → Post (xs.foldlM f b) I
  | [], _, _, hb => .pure hb
  | x :: xs, hf, b, hb => (List.foldlM_cons (f := f) (a := x) (l := xs) (b := b)).symm ▸
      .bind (hf b x List.mem_cons_self hb) fun c hc =>
        Post.foldlM I xs (fun b y hy => hf b y (List.mem_cons_of_mem _ hy)) c hc

/-- Changing the types of a signature keeps its names. -/
private theorem keys_map_snd {α β : Type} (g : β → β) (l : List (α × β)) :
    ListMap.keys (l.map fun x => (x.1, g x.2)) = ListMap.keys l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ListMap.keys, ih]

/-- **Substituting types in a procedure keeps `BracketPre`**: it keeps the parameter names, the
    variables of the contract and the CFG labels. -/
theorem substProc_bracketPre (S : Subst) {p : Procedure} (hp : BracketPre p) :
    BracketPre (GenOpaqueTypeParams.substProc S p) := by
  have hc : ∀ c : String × Procedure.Check, ClauseReadsLe
      (match c with | (l, c) => (l, { c with expr := c.expr.applyTypeSubst S })) c :=
    fun ⟨_, c⟩ => ⟨rfl, fun x hx => (congrArg (x ∈ ·) (getVars_applyTypeSubst c.expr S)).mp hx⟩
  refine hp.transfer (keys_map_snd _ _) (keys_map_snd _ _) (rel₂_map_of fun c _ => hc c)
    (rel₂_map_of fun c _ => hc c) fun g opq hg => ?_
  simp only [GenOpaqueTypeParams.substProc] at hg
  split at hg <;> cases hg
  exact ⟨_, _, ‹_›, by simp [Imperative.CFG.labels]⟩

/-- Every procedure of `ds` meets `BracketPre`. -/
private abbrev ProcsOK (ds : List Decl) : Prop := ∀ p md, Decl.proc p md ∈ ds → BracketPre p

/-- The opaque type declarations `mkOpaqueSubst` returns are not procedures. -/
private theorem mkOpaqueSubst_post (taken : Std.HashSet String) (name : String)
    (tyVars : List TyIdentifier) :
    Post (GenOpaqueTypeParams.mkOpaqueSubst taken name tyVars) fun r => ProcsOK r.1 := by
  unfold GenOpaqueTypeParams.mkOpaqueSubst
  exact .bind (Post.true _) fun _ _ => .pure fun p md h => by
    simp [GenOpaqueTypeParams.opaqueTypes, Decl.opaqueType] at h

/-- Replacing the type parameters of a procedure meeting `BracketPre` gives declarations whose
    procedures meet it. -/
private theorem genOpaqueProc_post (taken : Std.HashSet String) {proc : Procedure}
    (md : MetaData Expression) (hp : BracketPre proc) :
    Post (GenOpaqueTypeParams.genOpaqueProc taken proc md) ProcsOK := by
  unfold GenOpaqueTypeParams.genOpaqueProc
  dsimp only
  split
  · exact .pure fun q _ h => by simp only [List.mem_singleton, Decl.proc.injEq] at h; exact h.1 ▸ hp
  · refine .bind (mkOpaqueSubst_post _ _ _) fun r hr => .pure fun q md' h => ?_
    rcases List.mem_append.1 h with h | h
    · exact hr q md' h
    · simp only [List.mem_singleton, Decl.proc.injEq] at h
      exact h.1 ▸ substProc_bracketPre _ hp

/-- Appending declarations whose procedures meet `BracketPre` keeps them meeting it. -/
private theorem procsOK_append {acc : Array Decl} {ds : List Decl} (ha : ProcsOK acc.toList)
    (hd : ProcsOK ds) : ProcsOK (acc ++ ds.toArray).toList := fun q md h => by
  have h' : Decl.proc q md ∈ acc.toList ∨ Decl.proc q md ∈ ds := by simpa using h
  exact h'.elim (ha q md) (hd q md)

/-- Replacing the type parameters of a lemma gives no procedure. -/
private theorem genOpaqueLemma_post (taken : Std.HashSet String) (l : Lemma)
    (md : MetaData Expression) : Post (GenOpaqueTypeParams.genOpaqueLemma taken l md) ProcsOK := by
  unfold GenOpaqueTypeParams.genOpaqueLemma
  dsimp only
  split
  · exact .pure fun q _ h => by simp at h
  · exact .bind (mkOpaqueSubst_post _ _ _) fun r hr => .pure fun q md' h => by
      rcases List.mem_append.1 h with h | h
      · exact hr q md' h
      · simp at h

/-- `runAvoiding` returns a program whose procedures meet `BracketPre` when the input's do. -/
private theorem runAvoiding_post (taken : Std.HashSet String) {p : Program}
    (hP : EveryProc BracketPre p) :
    Post (GenOpaqueTypeParams.runAvoiding taken p) (EveryProc BracketPre) := by
  unfold GenOpaqueTypeParams.runAvoiding
  refine .bind (Post.foldlM (fun acc : Array Decl => ProcsOK acc.toList) _ (fun acc d hd ha => ?_)
    #[] nofun) fun out hout => .pure hout
  have hpush : ProcsOK (acc.push d).toList := by
    simpa only [Array.push_eq_append] using
      procsOK_append (ds := [d]) ha fun q md h => hP q md (List.mem_singleton.1 h ▸ hd)
  split
  · split
    · exact .pure hpush
    · split
      · exact .throw
      · exact .bind (genOpaqueProc_post _ _ (hP _ _ hd)) fun _ hc => .pure (procsOK_append ha hc)
  · exact .bind (genOpaqueLemma_post _ _ _) fun _ hc => .pure (procsOK_append ha hc)
  · exact .pure hpush

/-- Closing the type variables of lemmas keeps every procedure. -/
private theorem closeLemmaTypeVarsAvoiding_procs (taken : Std.HashSet String) {p : Program}
    (hP : EveryProc BracketPre p) :
    EveryProc BracketPre (GenOpaqueTypeParams.closeLemmaTypeVarsAvoiding taken p) := by
  unfold GenOpaqueTypeParams.closeLemmaTypeVarsAvoiding
  have key : ∀ (l : List Decl) (acc : Array Decl) (t : Std.HashSet String), ProcsOK l →
      ProcsOK acc.toList → ProcsOK (l.foldl (init := (acc, t)) fun (acc, taken) d =>
        match d with
        | .lemma l md =>
          let (ds, taken) := (match (annotTyVars l.e).eraseDups with
            | [] => ([.lemma l md], taken)
            | tvs =>
              let bases := tvs.mapIdx fun i _ =>
                s!"{GenOpaqueTypeParams.freeTyPrefix}{FreshPlainName.sanitize l.name}_{i}"
              let (names, taken) := Strata.Name.freshNames taken bases
              let (decls, S) := GenOpaqueTypeParams.opaqueTypes (tvs.zip names)
              (decls ++ [.lemma { l with typeArgs := [], e := l.e.applyTypeSubst S } md], taken) :
            List Decl × Std.HashSet String)
          (acc ++ ds.toArray, taken)
        | d => (acc.push d, taken)).1.toList := by
    intro l
    induction l with
    | nil => exact fun _ _ _ h => h
    | cons d l ih =>
      intro acc t hl ha
      have hl' : ProcsOK l := fun q md h => hl q md (List.mem_cons_of_mem _ h)
      rw [List.foldl_cons]
      refine ih _ _ hl' ?_
      cases d with
      | lemma lm md =>
        dsimp only
        split <;> refine procsOK_append ha fun q md h => ?_ <;>
          simp [GenOpaqueTypeParams.opaqueTypes, Decl.opaqueType] at h
      | _ =>
        simpa only [Array.push_eq_append] using
          procsOK_append (ds := [_]) ha fun q md h => hl q md (List.mem_singleton.1 h ▸ .head _)
  exact key p.decls #[] taken hP nofun

/-- A `CoreTransformM` program that first reads the state runs as its continuation at that
    state. -/
private theorem run_get_bind {α : Type} (f : CoreTransformState → CoreTransformM α)
    (s : CoreTransformState) : (get >>= f).run s = (f s).run s := rfl

/-- **Replacing type parameters by opaque types keeps `BracketPre` of every procedure**: the
    pass substitutes types in procedures, which keeps their parameter names, the variables of
    their contracts and their CFG labels, and adds only type declarations and lemmas. -/
theorem genOpaqueTypeParams_keeps_bracketPre :
    PhaseKeeps genOpaqueTypeParamsPipelinePhase (EveryProc BracketPre) := by
  intro prog out hr hP q md hq
  obtain ⟨s, s', b, h⟩ := hr
  have e : genOpaqueTypeParamsPipelinePhase.transform prog = get >>= fun st =>
      Transform.withClaimedPrefixes "genOpaqueTypeParams"
        [GenOpaqueTypeParams.opaqueTypePrefix, GenOpaqueTypeParams.freeTyPrefix] prog
        (fun free => genOpaqueTypeParams prog (avoid := !free) (extra := factoryNames st.factory))
        (recorded := fun _ out =>
          [GenOpaqueTypeParams.opaqueTypePrefix, GenOpaqueTypeParams.freeTyPrefix].filter
            (Transform.declaresWithPrefix out)) := rfl
  rw [e, run_get_bind] at h
  obtain ⟨_, _, _, out₀, h₀, -, hout⟩ := withClaimedPrefixes_run h
  have hpost : ∀ avoid extra,
      Post (genOpaqueTypeParams prog avoid extra) fun r => EveryProc BracketPre r.2 :=
    fun _ _ => .bind (runAvoiding_post _ hP) fun _ hw =>
      .pure (closeLemmaTypeVarsAvoiding_procs _ hw)
  rw [hout] at hq
  exact hpost _ _ _ _ _ h₀ q md hq

end -- public section

end Transport
end Core
