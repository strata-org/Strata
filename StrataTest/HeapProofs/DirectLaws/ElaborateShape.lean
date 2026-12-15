/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Lean
import all Strata.Transform.HeapLowering.ConcreteSource
import all Strata.Transform.HeapLowering
import all Strata.Languages.Core.HeapApi
import all Strata.Languages.Core.ConcreteHeap
import all Strata.Languages.Core.ConcreteHeapSupport

/-! # Direct heap laws: the declaration shape of a hosted elaboration

The laws' layer-2 subject is the runtime factory of the checked program. This module
pins the declaration-list shape of `Concrete.elaborate`'s output on the hosted path:
the generated head (`supportDeclsBeforeHeap`), the client's hoisted schema types, the
storage block, the filtered after-heap support functions, and the client tail —
together with the two facts `elaborate` establishes on the way out: the output passed
`outputNameConflict?`, and no client declaration bears a reserved API name.

`elaborate` assembles from the client as written. The frontend and the verifier use
`Concrete.elaborateForPipeline`, which applies the same `assemble` to the client that
the public checker returns and then type checks the result. The shape is stated here
for `elaborate` only.

`assemble` and `fieldsBlock` are private to the elaborator's module. Their
unfolding lemmas are generated below by reflexivity against the environment's
stored values (`assemble_unfold`, `fieldsBlock_unfold`), so no definition is
copied: if the elaborator changes, these lemmas and this proof follow or break
loudly. -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda Core Core.Heap Core.Heap.Concrete

/-! ## Unfolding lemmas for the elaborator's private definitions -/

open Lean Elab in
run_cmd Command.liftTermElabM do
  let env ← getEnv
  let privRoot := Name.num `_private.Strata.Transform.HeapLowering.ConcreteSource 0
  let mk (short : String) (target : Name) : TermElabM Unit := do
    let priv := privRoot ++ Name.mkStr `Core.Heap.Concrete short
    let some info := env.find? priv
      | throwError "missing private declaration {priv}"
    let lhs := mkConst priv (info.levelParams.map mkLevelParam)
    let eqTy ← Meta.mkEq lhs info.value!
    let proof ← Meta.mkEqRefl lhs
    addDecl <| .thmDecl
      { name := target, levelParams := info.levelParams, type := eqTy, value := proof }
  mk "assemble" `Core.Heap.Proofs.DirectLaws.assemble_unfold
  mk "fieldsBlock" `Core.Heap.Proofs.DirectLaws.fieldsBlock_unfold

/-! ## The shape of a hosted elaboration -/

/-- Reassociation witness: a list of the assembled form matches the stated five-segment
    shape with the schema types and the client tail as the witnesses. -/
private theorem exists_split_tail {h types s f m : List Decl} :
    ∃ ts tail, h ++ types ++ (s ++ f) ++ m = h ++ ts ++ s ++ f ++ tail :=
  ⟨types, m, by simp [List.append_assoc]⟩

/-- A hosted program that `Concrete.elaborate` accepts comes back with the generated
    head first: the support declarations specialized to the client's field schema, the
    client's hoisted schema types, the storage block, and the after-heap support
    functions (all of them, `Heap.new` included only for allocating clients), followed
    by the client's remaining declarations. On the way `elaborate` also established
    that the output has no duplicate global or runtime-function name
    (`outputNameConflict?`), and that no client declaration bears a reserved API
    name. -/
theorem elaborate_hosted_shape (p q : Program) (moreFns : Lambda.Factory CoreLParams)
    (hconc : isConcreteProgram p = Bool.false)
    (hhosted : Hosting.hostedDetect p = Bool.true)
    (helab : Concrete.elaborate p moreFns = .ok q) :
    (∃ types clientTail : List Decl,
      q.decls = supportDeclsBeforeHeap (HeapInfo.ofDecls p.decls) ++ types
        ++ storageDecls (HeapInfo.ofDecls p.decls).fields
        ++ (supportDeclsAfterHeap.filter fun d =>
             (p.callSites.any (·.procName == heapNewProc.header.name.name))
               || !(d.getProc?.any isHeapNew))
        ++ clientTail) ∧
    outputNameConflict? q = none ∧
    p.decls.findSome? (fun d =>
      (((declaredNames [d]).find? (declaredNames apiDecls).contains).map (d, ·))) = none := by
  unfold Concrete.elaborate at helab
  rw [hconc, hhosted] at helab
  simp only [reduceIte, bind, Except.bind] at helab
  rw [ite_eq_right (by decide)] at helab
  split at helab
  next e he => contradiction
  next x names =>
  have hfind : List.findSome?
      (fun d => Option.map (fun x => (d, x))
        (List.find? (declaredNames apiDecls).contains (declaredNames [d]))) p.decls = none := by
    cases hfs : List.findSome?
        (fun d => Option.map (fun x => (d, x))
          (List.find? (declaredNames apiDecls).contains (declaredNames [d]))) p.decls with
    | none => rfl
    | some dn =>
      rcases dn with ⟨d, n⟩
      unfold checkClientNames at names
      simp only [hfs, throw, throwThe, MonadExceptOf.throw] at names
      contradiction
  split at helab
  next e heqcheck => exact absurd helab (by simp)
  next u heqcheck =>
  rw [assemble_unfold, fieldsBlock_unfold] at helab
  simp only [bind, Except.bind] at helab
  split at helab
  next xs e heqscopes => simp at helab
  next xs v heqscopes =>
  split at helab
  next n => simp [throw, throwThe, MonadExceptOf.throw] at helab
  next xconf hconfne =>
  simp only [pure, Except.pure, Except.ok.injEq] at helab
  refine ⟨?_, ?_, hfind⟩
  · rw [← helab]
    exact exists_split_tail
  · cases hc : outputNameConflict? q with
    | none => rfl
    | some n =>
      rw [← helab] at hc
      exact (hconfne n hc).elim

end Core.Heap.Proofs.DirectLaws
