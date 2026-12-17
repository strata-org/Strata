/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NamesAvoid

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.ProgramPredicates
public import Strata.Languages.Core.Analysis.WPPipelineSoundness
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.FactoryTransport
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.DatatypeFnsApartKept
import all Strata.Languages.Core.Program

/-! # The facts of type checking a rewrite of procedure bodies keeps

The structures `CheckedToSpecialized` to `CheckedToStructured` carry facts of the type-checked
program along the pipeline. Many of them read only the declarations other than procedures, the
headers and contracts of the procedures, and the runtime factories of the declarations: a phase
that rewrites only procedure bodies and keeps the state's factory keeps them. This file proves
it for every such fact, from the equality of the declarations with procedure bodies forgotten
(`LoopElim.eraseBody`).

Key theorems: `contractOpsBefore_of_eraseBody`, `contractOpsAnnotated_of_eraseBody`,
`progSigsClosed_of_eraseBody`, `funcsNotSelfNamed_of_eraseBody`, `progInstancesStable_of_eraseBody`,
`dtFnsApart_of_eraseBody`, `precondsTypeCheck_of_eraseBody`, `procNamesUnique_of_eraseBody`,
`typeNamesNotOpaque_of_eraseBody`, `proc_of_eraseBody`, `nonProc_of_eraseBody`,
`funcs_of_eraseBody`, `runtimeFactoryOf_all_of_eraseBody`, `forall_decl_of_eraseBody`,
`forall_proc_of_eraseBody`, `flatMap_of_eraseBody`, `filterMap_of_eraseBody`,
`lemmaOpsAnnotated_of_eraseBody`. -/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core

open _root_.Core.Specification.Analysis.WPPipeline.LoopElim
  (eraseBody runtimeFactoryOf_map_eraseBody runtimeFactoryOf_eq_of_eraseBody)

variable {p p' : Program}

/-- A procedure of a program whose declarations with procedure bodies forgotten are those of `p`
    is a procedure of `p` with the same metadata, header and contract. -/
theorem proc_of_eraseBody (hd : p.decls.map eraseBody = p'.decls.map eraseBody)
    {q' : Procedure} {md : Imperative.MetaData Expression} (hm : Decl.proc q' md ∈ p'.decls) :
    ∃ q, Decl.proc q md ∈ p.decls ∧ q'.header = q.header ∧ q'.spec = q.spec := by
  obtain ⟨d, hd, he⟩ := List.mem_map.1 (hd ▸ List.mem_map_of_mem hm)
  cases d <;> simp only [eraseBody, Decl.proc.injEq, reduceCtorEq] at he
  obtain ⟨hq, rfl⟩ := he
  exact ⟨_, hd, (congrArg (·.header) hq).symm, (congrArg (·.spec) hq).symm⟩

/-- A declaration other than a procedure of a program whose declarations with procedure bodies
    forgotten are those of `p` is a declaration of `p`. -/
theorem nonProc_of_eraseBody (hd : p.decls.map eraseBody = p'.decls.map eraseBody) {d' : Decl}
    (hm : d' ∈ p'.decls) (hn : ∀ q md, d' ≠ .proc q md) : d' ∈ p.decls := by
  obtain ⟨d, hd, he⟩ := List.mem_map.1 (hd ▸ List.mem_map_of_mem hm)
  have he' : eraseBody d' = d' := by cases d' <;> first | rfl | exact absurd rfl (hn _ _)
  cases d <;> first | exact he.trans he' ▸ hd | exact absurd (he.trans he').symm (hn _ _)

/-- The functions of a declaration of a program whose declarations with procedure bodies
    forgotten are those of `p` are the functions of a declaration of `p`. -/
theorem funcs_of_eraseBody (hd : p.decls.map eraseBody = p'.decls.map eraseBody) {d' : Decl}
    (hm : d' ∈ p'.decls) : ∃ d ∈ p.decls, d'.funcs = d.funcs := by
  obtain ⟨d, hd, he⟩ := List.mem_map.1 (hd ▸ List.mem_map_of_mem hm)
  have hf : ∀ d : Decl, (eraseBody d).funcs = d.funcs := fun d => by cases d <;> rfl
  exact ⟨d, hd, by rw [← hf d', ← he, hf]⟩

/-- Forgetting procedure bodies keeps the runtime factory of all the declarations. -/
theorem runtimeFactoryOf_all_of_eraseBody (hd : p.decls.map eraseBody = p'.decls.map eraseBody)
    (base : Lambda.Factory CoreLParams) :
    runtimeFactoryOf base p'.decls = runtimeFactoryOf base p.decls := by
  rw [← runtimeFactoryOf_map_eraseBody _ p'.decls, ← hd, runtimeFactoryOf_map_eraseBody]

/-- A property of declarations that holds of a procedure with any body when it holds of the
    procedure holds of every declaration of a program whose declarations with procedure bodies
    forgotten are those of `p`, when it holds of every declaration of `p`. -/
theorem forall_decl_of_eraseBody (hd : p.decls.map eraseBody = p'.decls.map eraseBody)
    {P : Decl → Prop} (hP : ∀ q md b, P (.proc q md) → P (.proc { q with body := b } md))
    (hp : ∀ d ∈ p.decls, P d) : ∀ d ∈ p'.decls, P d := fun d' hm => by
  have hE : ∀ d, P d → P (eraseBody d) := fun d h => by
    cases d <;> first | exact hP _ _ _ h | exact h
  have hE' : ∀ d, P (eraseBody d) → P d := fun d h => by
    cases d with
    | proc q md => exact hP { q with body := .abstract } md q.body h
    | _ => exact h
  obtain ⟨d, hd, he⟩ := List.mem_map.1 (hd ▸ List.mem_map_of_mem hm)
  exact hE' d' (he ▸ hE d (hp d hd))

/-- A property of procedures that holds of a procedure with any body when it holds of the
    procedure holds of every procedure of a program whose declarations with procedure bodies
    forgotten are those of `p`, when it holds of every procedure of `p`. -/
theorem forall_proc_of_eraseBody (hd : p.decls.map eraseBody = p'.decls.map eraseBody)
    {Q : Procedure → Prop} (hQ : ∀ q b, Q q → Q { q with body := b })
    (hp : ∀ q md, Decl.proc q md ∈ p.decls → Q q) :
    ∀ q md, Decl.proc q md ∈ p'.decls → Q q := fun q md hq =>
  forall_decl_of_eraseBody hd (P := fun d => ∀ q md, d = .proc q md → Q q)
    (fun q md b hq' q₀ md₀ he => by cases he; exact hQ q b (hq' q md rfl))
    (fun _ hd q md he => hp q md (he ▸ hd)) _ hq q md rfl

/-- The concatenation of a list that every declaration gives is the same for two programs whose
    declarations with procedure bodies forgotten agree, when a declaration and its procedure body
    forgotten give the same list. -/
theorem flatMap_of_eraseBody (hd : p.decls.map eraseBody = p'.decls.map eraseBody)
    {α : Type} (g : Decl → List α) (hg : ∀ d, g (eraseBody d) = g d) :
    p'.decls.flatMap g = p.decls.flatMap g := by
  simpa only [List.flatMap_map, hg] using (congrArg (·.flatMap g) hd).symm

/-- The values a partial map gives the declarations are the same for two programs whose
    declarations with procedure bodies forgotten agree, when a declaration and its procedure body
    forgotten give the same value. -/
theorem filterMap_of_eraseBody (hd : p.decls.map eraseBody = p'.decls.map eraseBody)
    {α : Type} (g : Decl → Option α) (hg : ∀ d, g (eraseBody d) = g d) :
    p'.decls.filterMap g = p.decls.filterMap g := by
  simpa only [List.filterMap_map, Function.comp_def, hg] using
    (congrArg (·.filterMap g) hd).symm

/-- **A rewrite of procedure bodies that keeps the factory keeps every contract operator annotated
    as the declarations before its procedure say** (`ContractOpsBefore`): each operator of each
    `requires` and `ensures` clause stays annotated at an instance of its signature in the runtime
    factory of the declarations before the procedure. -/
theorem contractOpsBefore_of_eraseBody {s s' : Transform.CoreTransformState}
    (hd : p.decls.map eraseBody = p'.decls.map eraseBody) (hF : s'.factory = s.factory)
    (h : ContractOpsBefore s p) : ContractOpsBefore s' p' := fun q' md hm e he => by
  obtain ⟨q, hq, hh, hs⟩ := proc_of_eraseBody hd hm
  rw [hF, hh, ← runtimeFactoryOf_eq_of_eraseBody hd]
  exact h q md hq e (hs ▸ he)

/-- **A rewrite of procedure bodies that keeps the factory keeps every contract operator annotated
    as the program's functions say** (`ContractOpsAnnotated`): each operator of each `requires` and
    `ensures` clause stays annotated at an instance of its signature in the runtime factory of all
    the declarations. -/
theorem contractOpsAnnotated_of_eraseBody {s s' : Transform.CoreTransformState}
    (hd : p.decls.map eraseBody = p'.decls.map eraseBody) (hF : s'.factory = s.factory)
    (h : ContractOpsAnnotated s p) : ContractOpsAnnotated s' p' := fun _ md hm e he => by
  obtain ⟨q, hq, -, hs⟩ := proc_of_eraseBody hd hm
  rw [hF, runtimeFactoryOf_all_of_eraseBody hd]
  exact h q md hq e (hs ▸ he)

/-- **A rewrite of procedure bodies that keeps the factory keeps the lemmas' operators annotated
    as the program's functions say** (`Base.lemmaOpsAnnotated`). -/
theorem lemmaOpsAnnotated_of_eraseBody {s s' : Transform.CoreTransformState}
    (hd : p.decls.map eraseBody = p'.decls.map eraseBody) (hF : s'.factory = s.factory)
    (h : ∀ l md, Decl.lemma l md ∈ p.decls →
      Lambda.OpsConsistent (runtimeFactoryOf s.factory p.decls) l.e) :
    ∀ l md, Decl.lemma l md ∈ p'.decls →
      Lambda.OpsConsistent (runtimeFactoryOf s'.factory p'.decls) l.e := fun l md hm => by
  rw [hF, runtimeFactoryOf_all_of_eraseBody hd]
  exact h l md (nonProc_of_eraseBody hd hm nofun)

/-- **A rewrite of procedure bodies keeps the type variables of every program function's signature
    among its type parameters** (`ProgSigsClosed`): it keeps every function declaration. -/
theorem progSigsClosed_of_eraseBody (hd : p.decls.map eraseBody = p'.decls.map eraseBody)
    (h : ProgSigsClosed p) : ProgSigsClosed p' := fun _ hm f hf =>
  (funcs_of_eraseBody hd hm).elim fun d ⟨hdm, he⟩ => h d hdm f (he ▸ hf)

/-- **A rewrite of procedure bodies keeps every non-recursive function's expressions from naming
    it** (`FuncsNotSelfNamed`): it keeps every function declaration. -/
theorem funcsNotSelfNamed_of_eraseBody (hd : p.decls.map eraseBody = p'.decls.map eraseBody)
    (h : FuncsNotSelfNamed p) : FuncsNotSelfNamed p' := fun f md hm =>
  h f md (nonProc_of_eraseBody hd hm nofun)

/-- **A rewrite of procedure bodies that keeps the factory keeps the functions generated for the
    datatypes named apart from each other and from the factory's** (`DatatypeFnsApart`): it keeps
    every datatype declaration. -/
theorem dtFnsApart_of_eraseBody {s s' : Transform.CoreTransformState}
    (hd : p.decls.map eraseBody = p'.decls.map eraseBody) (hF : s'.factory = s.factory)
    (h : DatatypeFnsApart s p) : DatatypeFnsApart s' p' := by
  have he : ∀ d, dtFns (eraseBody d) = dtFns d := fun d => by cases d <;> rfl
  refine DatatypeFnsApart.of_decls_eq h ?_ hF
  rw [← flatMap_dtFns_map he p'.decls, ← hd, flatMap_dtFns_map he]

/-- **A rewrite of procedure bodies keeps every instance of a polymorphic program function one
    under type substitution** (`ProgInstancesStable`): it keeps every function declaration. -/
theorem progInstancesStable_of_eraseBody (hd : p.decls.map eraseBody = p'.decls.map eraseBody)
    (h : ProgInstancesStable p) : ProgInstancesStable p' := fun _ hm g0 hg =>
  (funcs_of_eraseBody hd hm).elim fun d ⟨hdm, he⟩ => h d hdm g0 (he ▸ hg)

/-- **A rewrite of procedure bodies keeps the preconditions of every procedure typed.** -/
theorem precondsTypeCheck_of_eraseBody (hd : p.decls.map eraseBody = p'.decls.map eraseBody)
    (h : ∀ q md, Decl.proc q md ∈ p.decls → PrecondsTypeCheck q) :
    ∀ q md, Decl.proc q md ∈ p'.decls → PrecondsTypeCheck q := fun _ md hm =>
  (proc_of_eraseBody hd hm).elim fun q ⟨hq, _, hs⟩ lc hlc => h q md hq lc (hs ▸ hlc)

/-- **A rewrite of procedure bodies keeps the procedure names unique.** -/
theorem procNamesUnique_of_eraseBody (hd : p.decls.map eraseBody = p'.decls.map eraseBody)
    (h : p.ProcNamesUnique) : p'.ProcNamesUnique := fun n => by
  have he : ∀ l : List Decl, (l.filter (Decl.isProcNamed n)).length =
      ((l.map eraseBody).filter (Decl.isProcNamed n)).length := fun l => by
    rw [List.filter_map, List.length_map]
    exact congrArg List.length (List.filter_congr fun d _ => by cases d <;> rfl)
  rw [he, ← hd, ← he]
  exact h n

/-- **A rewrite of procedure bodies keeps every declared type named unlike a generated opaque
    type** (`TypeNamesNotOpaque`): it keeps the names and kinds of all declarations. -/
theorem typeNamesNotOpaque_of_eraseBody (hd : p.decls.map eraseBody = p'.decls.map eraseBody)
    (h : TypeNamesNotOpaque p) : TypeNamesNotOpaque p' := by
  have hk : ∀ d, TypeSpec.declNameKind (eraseBody d) = TypeSpec.declNameKind d := fun d => by
    cases d <;> rfl
  have hn : ∀ d, (eraseBody d).names = d.names := fun d => by cases d <;> rfl
  have he : ∀ P : Program, TypeSpec.programNamesOfKind P .type =
      ((P.decls.map eraseBody).filter (TypeSpec.declNameKind · == .type)).flatMap Decl.names :=
    fun P => by simp only [TypeSpec.programNamesOfKind, List.filter_map, List.flatMap_map,
      Function.comp_def, hk, hn]
  exact fun n hm => h n (by rwa [he, ← hd, ← he] at hm)

end Core.Specification.Analysis.WPPipeline

end -- public section
