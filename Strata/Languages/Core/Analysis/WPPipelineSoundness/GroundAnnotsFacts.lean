/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness

/-! # Programs made of declarations of a program keep the ground-annotation facts

`ProgSigTypeArgs`, `ProgAnnotsGround`, `ProgOpsOver` and `ProgFuncsTyVarFree` read each
declaration alone, so a program whose declarations are declarations of `p` keeps them
(`ProgAnnotsGround.of_sub`, `ProgOpsOver.of_sub`), and the facts about functions only need the
declarations with functions (`ProgSigTypeArgs.of_sub`, `ProgFuncsTyVarFree.of_sub`,
`ProgFuncAnnotsGround.of_sub`). `ProgOpsOver` for any names `N` that hold of the program's
functions gives it for the names of the program's own functions (`ProgOpsOver.own`).

Key theorems: `ProgAnnotsGround.of_sub`, `ProgOpsOver.of_sub`, `ProgOpsOver.own`,
`ProgSigTypeArgs.of_sub`, `ProgFuncsTyVarFree.of_sub`, `ProgFuncAnnotsGround.of_sub`,
`OpsOver.mono`. -/

namespace Core.Specification.Analysis.WPPipeline

open Core Lambda Imperative

public section

/-- **A program whose declarations with functions are declarations of `p` keeps
    `ProgSigTypeArgs`**: the property reads each function alone. -/
theorem ProgSigTypeArgs.of_sub {p p' : Program} (h : ProgSigTypeArgs p)
    (hs : ∀ d ∈ p'.decls, ∀ f ∈ d.funcs, d ∈ p.decls) : ProgSigTypeArgs p' :=
  fun d hd f hf => h d (hs d hd f hf) f hf

/-- **A program whose declarations with functions are declarations of `p` keeps
    `ProgFuncsTyVarFree`**: the property reads each function alone. -/
theorem ProgFuncsTyVarFree.of_sub {p p' : Program} (h : ProgFuncsTyVarFree p)
    (hs : ∀ d ∈ p'.decls, ∀ f ∈ d.funcs, d ∈ p.decls) : ProgFuncsTyVarFree p' :=
  fun d hd f hf => h d (hs d hd f hf) f hf

/-- **A program whose declarations with functions are declarations of `p` keeps
    `ProgFuncAnnotsGround`**: the property reads each function alone. -/
theorem ProgFuncAnnotsGround.of_sub {p p' : Program} (h : ProgFuncAnnotsGround p)
    (hs : ∀ d ∈ p'.decls, ∀ f ∈ d.funcs, d ∈ p.decls) : ProgFuncAnnotsGround p' :=
  fun d hd f hf => h d (hs d hd f hf) f hf

/-- **A program whose declarations are declarations of `p` keeps `ProgAnnotsGround`**: the
    property reads each declaration alone. -/
theorem ProgAnnotsGround.of_sub {p p' : Program} (h : ProgAnnotsGround p)
    (hs : ∀ d ∈ p'.decls, d ∈ p.decls) : ProgAnnotsGround p' where
  procs q md hq := h.procs q md (hs _ hq)
  funcs d hd := h.funcs d (hs d hd)
  axioms a md ha := h.axioms a md (hs _ ha)
  distinct n es md hd := h.distinct n es md (hs _ hd)

/-- **`OpsOver` is weaker on fewer names and more type variables.** -/
theorem OpsOver.mono {N N' A A' : String → Prop} {e : Expression.Expr} (h : OpsOver N A e)
    (hN : ∀ n, N' n → N n) (hA : ∀ a, A a → A' a) : OpsOver N' A' e :=
  fun y hy hn t ht a ha => hA a (h y hy (hN _ hn) t ht a ha)

/-- **A program whose declarations are declarations of `p` keeps `ProgOpsOver`**: the property
    reads each declaration alone. -/
theorem ProgOpsOver.of_sub {N : String → Prop} {p p' : Program} (h : ProgOpsOver N p)
    (hs : ∀ d ∈ p'.decls, d ∈ p.decls) : ProgOpsOver N p' where
  procs q md hq := h.procs q md (hs _ hq)
  funcs d hd := h.funcs d (hs d hd)
  axioms a md ha := h.axioms a md (hs _ ha)
  distinct n es md hd := h.distinct n es md (hs _ hd)
  names d hd := h.names d (hs d hd)

/-- **`ProgOpsOver N` gives `ProgOpsOver` for the names of the program's own functions**, which
    `N` holds of. -/
theorem ProgOpsOver.own {N : String → Prop} {p : Program} (h : ProgOpsOver N p) :
    ProgOpsOver (ProgFuncName p) p := by
  have hN : ∀ n, ProgFuncName p n → N n := fun _ ⟨d, hd, f, hf, he⟩ => he ▸ h.names d hd f hf
  refine ⟨fun q md hq => ?_, fun d hd f hf e he => (h.funcs d hd f hf e he).mono hN fun _ h => h,
    fun a md ha => (h.axioms a md ha).mono hN fun _ h => h,
    fun n es md hd e he => (h.distinct n es md hd e he).mono hN fun _ h => h,
    fun d hd f hf => ⟨d, hd, f, hf, rfl⟩⟩
  obtain ⟨hc, hb⟩ := h.procs q md hq
  exact ⟨fun c hc' => (hc c hc').mono hN fun _ h => h,
    fun ss o hs e he => (hb ss o hs e he).mono hN fun _ h => h⟩

/-- **A program whose declarations are declarations of `p` keeps `ProgOpsOver` for the names of
    its own functions**: they are functions of `p`. -/
theorem ProgOpsOver.of_sub_own {p p' : Program} (h : ProgOpsOver (ProgFuncName p) p)
    (hs : ∀ d ∈ p'.decls, d ∈ p.decls) : ProgOpsOver (ProgFuncName p') p' :=
  (h.of_sub hs).own

end

end Core.Specification.Analysis.WPPipeline
