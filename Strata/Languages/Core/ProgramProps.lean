/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Program
public import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.Util.ListUtilsProps
import Strata.Util.DecidableEqProps
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.Factory
import all Strata.Languages.Core.Program

/-! # Properties of Core programs

Facts about procedure lookup, declaration-order views of a `Program` and the expression
factories constructed from them.

Key results:
- `Program.Procedure.find?_eq_go` — procedure lookup is a scan of the declarations.
- `Program.Procedure.find?_of_procs_eq`, `Program.callSites_of_procs_eq` — procedure lookup
  and the calls of a program depend only on its procedures, in order.
- `Program.funcsAll_of_funcs` — a check on functions carries to a program whose functions agree
  with the original's on it; `noFuncPreconditions` and `noPolymorphicFunctions` are such checks.
- `Program.Procedure.find?_of_mem_of_getNames_nodup`, `Program.Procedure.find?_of_mem_of_suffix`
  — with distinct declared names, a procedure in the program is found under its own name.
- `Program.Procedure.find?_of_mem_of_procNames_nodup` — the same with only the procedure names
  distinct.
- `Program.factoryBeforeProcedure_eq_core_of_noFunctions` — when no user
  function and no datatype precedes a procedure, its visible factory is `Core.Factory`.
- `Program.factoryBeforeProcedure_getElem?_of_core`: the factory visible to a procedure
  resolves every name of `Core.Factory` as `Core.Factory` does, whatever precedes it;
  `Program.factoryBeforeProcedure_getElem?_of_base` is the same over any base factory.
- `Decl.extends_addToRuntimeFactory_func`, `Program.factoryBeforeProcedure_extends` — a
  declaration of a function that is not a constructor extends the factory, so the factory
  visible to a later procedure extends the one visible to an earlier one when only such
  declarations lie between them.
- `Program.declsBeforeProcedure_eq` — the declarations before the first procedure
  of a name are `declsBeforeProcedure` of that name.
- `Program.procNameOfBody?_of_mem` — if some procedure of the program has structured body `ss`,
  `procNameOfBody? ss` names a procedure of the program with that body.
- `Program.procNamesUnique_iff` — a program has unique procedure names exactly when its
  procedure names have no duplicates.
- `Program.procNameOfBody?_eq_ptr` — `procNameOfBody?` is its pointer-first form
  `procNameOfBodyPtr?`, which the compiler runs in its place (`@[csimp]`).
- `Program.Procedure.find?_alike` — in a program whose declarations are alike those of `p`
  (`Decls.Alike`: only procedure bodies differ, keeping their opacity), a procedure is one of
  `p` with another body of the same opacity; `Program.Procedure.find?_of_alike` is the converse
  direction, and `Decls.Alike.of_rel₂`, `Decls.Alike.rel₂`, `Decls.Alike.symm` relate alike
  lists to position-by-position relations.
- `Decl.BodyRel.structured_iff`, `.cfg_iff`, `.abstract_iff`, `.refl`, `.alike` — the relation
  `Decl.BodyRel R` replacing a structured procedure body `ss` by an `ss'` with `R ss ss'` and
  keeping every other declaration: its cases, reflexivity, and that it relates only alike
  declarations.
- `declFns`, `Decl.addToRuntimeFactory_eq`, `mem_foldl_addToRuntimeFactory` — adding a
  declaration to a runtime factory pushes the functions it contributes (`declFns`), so a function
  of an extended factory is one of the base's or one a declaration contributes.
- `Program.findProcByString?_decomp`, `Program.findProcByString?_of_decomp` — the procedure
  `findProcByString?` finds is the first procedure of that name, after the declarations
  `declsBeforeProcedure` returns; `Program.exists_findProcByString?_of_mem` — a declared procedure
  name is found. `coreIdent_eta` — a Core identifier is determined by its name.
-/

public section

namespace Core

open Imperative

/-- Procedure lookup is declaration lookup followed by extracting a procedure. -/
private theorem Program.Procedure.find?_eq_bind (P : Program) (x : Expression.Ident) :
    Program.Procedure.find? P x = (P.find? .proc x).bind Decl.getProc? := by
  unfold Program.Procedure.find?
  split
  · rename_i hnone; simp [hnone]
  · rename_i d hsome
    have hk := Program.find?_kind hsome
    match d, hk with
    | .proc p md, _ => simp [hsome, Decl.getProc, Decl.getProc?]

/-- Program lookup is the declaration-list scan specialized to the program's declarations. -/
theorem Program.find?_eq_go (P : Program) (k : DeclKind) (x : Expression.Ident) :
    P.find? k x = Program.find?.go k x P.decls := rfl

/-- Scanning an empty declaration list finds no declaration. -/
theorem Program.find?_go_nil {k : DeclKind} {x : Expression.Ident} :
    Program.find?.go k x [] = none := by rw [Program.find?.go]

/-- A declaration-list scan returns a matching head and otherwise scans the tail. -/
theorem Program.find?_go_cons {k : DeclKind} {x : Expression.Ident} (d : Decl) (ds : Decls) :
    Program.find?.go k x (d :: ds)
      = if (d.kind == k && d.name == x) = true then some d else Program.find?.go k x ds := by
  rw [Program.find?.go]

/-- A hit of the scan is a declaration of the list, with the requested name and kind. -/
private theorem Program.find?_go_mem {k : DeclKind} {x : Expression.Ident} :
    ∀ (decls : Decls) (d : Decl), Program.find?.go k x decls = some d →
      d ∈ decls ∧ d.name = x ∧ d.kind = k := by
  intro decls
  induction decls with
  | nil => intro d hd; simp [Program.find?.go] at hd
  | cons hd tl ih =>
    intro d hres
    unfold Program.find?.go at hres
    split at hres
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      cases hres
      exact ⟨List.mem_cons_self, hcond.2, hcond.1⟩
    · obtain ⟨hmem, hname, hkind⟩ := ih d hres
      exact ⟨List.mem_cons_of_mem _ hmem, hname, hkind⟩

/-- A match found in a declaration-list prefix remains the result after appending a suffix. -/
private theorem Program.find?_go_append_of_some {k : DeclKind} {x : Expression.Ident} :
    ∀ (ds es : Decls) (d : Decl), Program.find?.go k x ds = some d →
      Program.find?.go k x (ds ++ es) = some d := by
  intro ds
  induction ds with
  | nil => intro es d h; simp [Program.find?.go] at h
  | cons hd tl ih =>
    intro es d h
    rw [List.cons_append, Program.find?_go_cons]
    rw [Program.find?_go_cons] at h
    split at h
    · rename_i hcond; rw [ite_eq_left hcond]; exact h
    · rename_i hcond; rw [ite_eq_right hcond]; exact ih es d h

/-- If a declaration-list prefix has no match, scanning the appended list scans the suffix. -/
private theorem Program.find?_go_append_of_none {k : DeclKind} {x : Expression.Ident} :
    ∀ (ds es : Decls), Program.find?.go k x ds = none →
      Program.find?.go k x (ds ++ es) = Program.find?.go k x es := by
  intro ds
  induction ds with
  | nil => intro es _; simp
  | cons hd tl ih =>
    intro es h
    rw [List.cons_append, Program.find?_go_cons]
    rw [Program.find?_go_cons] at h
    split at h
    · exact absurd h (by simp)
    · rename_i hcond; rw [ite_eq_right hcond]; exact ih es h

/-- Procedure lookup is the declaration-list scan followed by extraction of a procedure. -/
theorem Program.Procedure.find?_eq_go (P : Program) (x : Expression.Ident) :
    Program.Procedure.find? P x
      = (Program.find?.go DeclKind.proc x P.decls).bind Decl.getProc? := by
  rw [Program.Procedure.find?_eq_bind, Program.find?_eq_go]

/-- A procedure that lookup returns is declared in the program under the looked-up name. -/
theorem Program.Procedure.find?_mem_decls (P : Program) (x : Expression.Ident) (q : Procedure)
    (h : Program.Procedure.find? P x = some q) :
    ∃ md, Decl.proc q md ∈ P.decls ∧ q.header.name = x := by
  rw [Program.Procedure.find?_eq_bind] at h
  revert h
  cases hgo : Program.find? P .proc x with
  | none => intro h; simp at h
  | some d =>
    intro h
    have hgo' : Program.find?.go DeclKind.proc x P.decls = some d := hgo
    obtain ⟨hmem, hname, hkind⟩ := Program.find?_go_mem P.decls d hgo'
    match d, hkind with
    | .proc p md, _ =>
      have h2 : Decl.getProc? (Decl.proc p md) = some q := by simpa using h
      have hg : Decl.getProc? (Decl.proc p md) = some p := rfl
      rw [hg] at h2
      have hpq : p = q := by simpa using h2
      subst hpq
      exact ⟨md, hmem, hname⟩

/-- A procedure found in a declaration-list prefix is found in the whole list. -/
theorem Program.Procedure.find?_append_of_some (ds es : Decls) (x : Expression.Ident)
    (q : Procedure) (h : Program.Procedure.find? { decls := ds } x = some q) :
    Program.Procedure.find? { decls := ds ++ es } x = some q := by
  rw [Program.Procedure.find?_eq_go] at h ⊢
  revert h
  cases hgo : Program.find?.go DeclKind.proc x ds with
  | none => intro h; simp at h
  | some d =>
    intro h
    rw [Program.find?_go_append_of_some ds es d hgo]
    exact h

/-- If a declaration-list prefix has no procedure of that name, lookup continues in the suffix. -/
theorem Program.Procedure.find?_append_of_none (ds es : Decls) (x : Expression.Ident)
    (h : Program.Procedure.find? { decls := ds } x = none) :
    Program.Procedure.find? { decls := ds ++ es } x
      = Program.Procedure.find? { decls := es } x := by
  rw [Program.Procedure.find?_eq_go] at h
  rw [Program.Procedure.find?_eq_go, Program.Procedure.find?_eq_go]
  have hgo : Program.find?.go DeclKind.proc x ds = none := by
    revert h
    cases hg : Program.find?.go DeclKind.proc x ds with
    | none => intro _; rfl
    | some d =>
      intro h
      have hk : d.kind = DeclKind.proc :=
        (Program.find?_go_mem ds d hg).2.2
      match d, hk with
      | .proc p md, _ => simp [Decl.getProc?] at h
  rw [Program.find?_go_append_of_none ds es hgo]

/-- An empty program contains no procedure. -/
theorem Program.Procedure.find?_nil (x : Expression.Ident) :
    Program.Procedure.find? { decls := [] } x = none := by
  rw [Program.Procedure.find?_eq_go]
  simp only [Program.find?_go_nil]
  rfl

/-- A procedure at the head of a program is found under its own name. -/
theorem Program.Procedure.find?_cons_proc_self (p : Procedure) (md : MetaData Expression)
    (L : Decls) :
    Program.Procedure.find? { decls := Decl.proc p md :: L } p.header.name = some p := by
  rw [Program.Procedure.find?_eq_go]
  rw [Program.find?_go_cons]
  rw [ite_eq_left (by simp [Decl.kind, Decl.name])]
  rfl

/-- A non-procedure declaration at the head does not affect procedure lookup. -/
private theorem Program.Procedure.find?_cons_not_proc (d : Decl) (L : Decls)
    (hkind : d.kind ≠ DeclKind.proc) (x : Expression.Ident) :
    Program.Procedure.find? { decls := d :: L } x
      = Program.Procedure.find? { decls := L } x := by
  rw [Program.Procedure.find?_eq_go, Program.Procedure.find?_eq_go]
  dsimp only
  rw [Program.find?_go_cons]
  rw [ite_eq_right (by simp [hkind])]

/-- Appending a non-procedure declaration cannot change procedure lookup. -/
theorem Program.Procedure.find?_append_singleton_not_proc (ds : Decls) (d : Decl)
    (hkind : d.kind ≠ DeclKind.proc) (x : Expression.Ident) :
    Program.Procedure.find? { decls := ds ++ [d] } x
      = Program.Procedure.find? { decls := ds } x := by
  cases hpre : Program.Procedure.find? { decls := ds } x with
  | some q => exact Program.Procedure.find?_append_of_some ds [d] x q hpre
  | none =>
    rw [Program.Procedure.find?_append_of_none ds [d] x hpre,
        Program.Procedure.find?_cons_not_proc d [] hkind x,
        Program.Procedure.find?_nil]

/-- Successful lookup in a singleton procedure program returns that procedure and its name. -/
theorem Program.Procedure.find?_singleton_proc (p : Procedure) (md : MetaData Expression)
    (x : Expression.Ident) (q : Procedure)
    (h : Program.Procedure.find? { decls := [Decl.proc p md] } x = some q) :
    x = p.header.name ∧ q = p := by
  rw [Program.Procedure.find?_eq_go] at h
  dsimp only at h
  rw [Program.find?_go_cons] at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have hx : x = p.header.name := by
      have hname := hcond.2; simp only [Decl.name] at hname; exact hname.symm
    refine ⟨hx, ?_⟩
    have h2 : Decl.getProc? (Decl.proc p md) = some q := by simpa using h
    have hg : Decl.getProc? (Decl.proc p md) = some p := rfl
    rw [hg] at h2
    exact (by simpa using h2 : p = q).symm
  · rw [Program.find?_go_nil] at h; simp at h

/-! ### Locating a procedure from a membership fact -/

/-- A procedure that occurs in a declaration list is what `Program.Procedure.find?` returns
    for its own name, provided the names that the list's procedure declarations introduce are
    distinct. -/
theorem Program.Procedure.find?_of_mem_of_procNames_nodup
    (L : Decls) (q : Procedure) (mdq : MetaData Expression)
    (hnodup : ((L.filter (fun d => d.kind == DeclKind.proc)).flatMap Decl.names).Nodup)
    (hmem : Decl.proc q mdq ∈ L) :
    Program.Procedure.find? { decls := L } q.header.name = some q := by
  have key : ∀ (M : Decls),
      ((M.filter (fun d => d.kind == DeclKind.proc)).flatMap Decl.names).Nodup →
      Decl.proc q mdq ∈ M →
      Program.find?.go DeclKind.proc q.header.name M = some (Decl.proc q mdq) := by
    intro M
    induction M with
    | nil => intro _ hm; simp at hm
    | cons d rest ih =>
      intro hnd hm
      rw [Program.find?_go_cons]
      rcases List.mem_cons.mp hm with heq | htl
      · rw [← heq]
        simp [Decl.kind, Decl.name]
      · obtain ⟨hndRest, hcond⟩ : ((rest.filter (fun d => d.kind == DeclKind.proc)).flatMap
            Decl.names).Nodup ∧
            ¬ ((d.kind == DeclKind.proc && d.name == q.header.name) = true) := by
          by_cases hk : d.kind = DeclKind.proc
          · have hkb : (d.kind == DeclKind.proc) = true := beq_iff_eq.2 hk
            rw [List.filter_cons_of_pos (p := fun (d : Decl) => d.kind == DeclKind.proc) hkb,
              List.flatMap_cons] at hnd
            obtain ⟨-, hndRest, hdisj⟩ := List.nodup_append.mp hnd
            refine ⟨hndRest, fun hc => ?_⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            have hdn : Decl.names d = [d.name] := by
              cases d <;> simp_all [Decl.kind, Decl.names]
            have hmemSelf : d.name ∈ Decl.names d := by rw [hdn]; simp
            have hqk : ((Decl.proc q mdq).kind == DeclKind.proc) = true := by simp [Decl.kind]
            have hqn : q.header.name ∈ Decl.names (Decl.proc q mdq) := by
              simp [Decl.names, Decl.name]
            have hmemRest : q.header.name ∈
                (rest.filter (fun d => d.kind == DeclKind.proc)).flatMap Decl.names :=
              List.mem_flatMap.mpr ⟨Decl.proc q mdq, List.mem_filter.2 ⟨htl, hqk⟩, hqn⟩
            exact hdisj d.name hmemSelf q.header.name hmemRest hc.2
          · have hkb : ¬ (d.kind == DeclKind.proc) = true := fun h => hk (beq_iff_eq.1 h)
            rw [List.filter_cons_of_neg (p := fun (d : Decl) => d.kind == DeclKind.proc)
              hkb] at hnd
            refine ⟨hnd, fun hc => hk ?_⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            exact hc.1
        rw [ite_eq_right hcond]
        exact ih hndRest htl
  rw [Program.Procedure.find?_eq_go]
  show (Program.find?.go DeclKind.proc q.header.name L).bind Decl.getProc? = some q
  rw [key L hnodup hmem]
  rfl

/-- A procedure that occurs in a declaration list is what `Program.Procedure.find?` returns
    for its own name, provided the list's declared names are distinct. -/
theorem Program.Procedure.find?_of_mem_of_getNames_nodup
    (L : Decls) (q : Procedure) (mdq : MetaData Expression)
    (hnodup : (Program.getNames.go L).Nodup)
    (hmem : Decl.proc q mdq ∈ L) :
    Program.Procedure.find? { decls := L } q.header.name = some q := by
  have hsub : List.Sublist ((L.filter (fun d => d.kind == DeclKind.proc)).flatMap Decl.names)
      (List.flatMap Decl.names L) :=
    List.Sublist.flatMap_of_sublist Decl.names List.filter_sublist
  have hnodupFlat : (List.flatMap Decl.names L).Nodup := by
    simpa only [Program.getNames.go] using hnodup
  exact Program.Procedure.find?_of_mem_of_procNames_nodup L q mdq (hnodupFlat.sublist hsub) hmem

/-- In a program with distinct declared names, a procedure in a suffix of its declarations is
    found under its own name. -/
theorem Program.Procedure.find?_of_mem_of_suffix
    (program : Program) (ds : Decls) (q : Procedure) (mdq : MetaData Expression)
    (hnodup : (Program.getNames.go program.decls).Nodup)
    (hsuffix : ds <:+ program.decls) (hmem : Decl.proc q mdq ∈ ds) :
    Program.Procedure.find? program q.header.name = some q := by
  obtain ⟨pre, hpre⟩ := hsuffix
  have hmemDecls : Decl.proc q mdq ∈ program.decls := by
    rw [← hpre]; exact List.mem_append_right _ hmem
  exact Program.Procedure.find?_of_mem_of_getNames_nodup program.decls q mdq hnodup hmemDecls

/-- If no function and no datatype is declared before `procName`, its visible factory is
    exactly `Core.Factory`. -/
theorem Program.factoryBeforeProcedure_eq_core_of_noFunctions
    {p : Program} {procName : String}
    (h : (p.declsBeforeProcedure procName).all fun d =>
      match d with
      | .func _ _ | .recFuncBlock _ _ | .type (.data _) _ => false
      | _ => true) :
    p.factoryBeforeProcedure procName = Core.Factory := by
  simp only [List.all_eq_true] at h
  unfold Program.factoryBeforeProcedure
  have go : ∀ decls : List Decl,
      (∀ d ∈ decls,
        (match d with
         | .func _ _ | .recFuncBlock _ _ | .type (.data _) _ => false
         | _ => true) = true) →
      decls.foldl Decl.addToRuntimeFactory Core.Factory = Core.Factory := by
    intro decls hdecls
    induction decls with
    | nil => rfl
    | cons d ds ih =>
        rw [List.foldl_cons]
        have hd := hdecls d (List.mem_cons_self)
        have hds : ∀ d ∈ ds,
            (match d with
             | .func _ _ | .recFuncBlock _ _ | .type (.data _) _ => false
             | _ => true) = true :=
          fun d hdmem => hdecls d (List.mem_cons_of_mem _ hdmem)
        cases d <;> (try cases ‹TypeDecl›) <;> simp at hd <;>
          simpa [Decl.addToRuntimeFactory, Decl.addFunctionsToFactory] using ih hds
  exact go (p.declsBeforeProcedure procName) h

/-- A declaration keeps the function its factory finds under a name: it only adds functions
    under new names. -/
theorem Decl.addToRuntimeFactory_getElem?_of_some {F : Lambda.Factory CoreLParams} {n : String}
    {fn : Lambda.LFunc CoreLParams} (d : Decl) (h : F[n]? = some fn) :
    (d.addToRuntimeFactory F)[n]? = some fn := by
  cases d with
  | type t md =>
    cases t with
    | data block =>
      simp only [Decl.addToRuntimeFactory]
      split
      · simp only [Lambda.FactoryG.append, ← Array.foldl_toList]
        exact Lambda.FactoryG.getElem?_foldl_pushIfNew_of _ h
      · exact h
    | _ => exact h
  | func f md => exact Lambda.FactoryG.getElem?_foldl_pushIfNew_of [f.toLFunc] h
  | recFuncBlock fs md =>
    simp only [Decl.addToRuntimeFactory, Decl.addFunctionsToFactory]
    rw [← List.foldl_map]
    exact Lambda.FactoryG.getElem?_foldl_pushIfNew_of _ h
  | _ => exact h

/-- **The base factory stays visible.** The factory visible to a procedure over `base`
    resolves every name of `base` as `base` does, whatever the program declares before the
    procedure: declarations only add functions under new names. -/
theorem Program.factoryBeforeProcedure_getElem?_of_base (p : Program) (procName : String)
    {base : Lambda.Factory CoreLParams} {n : String} {fn : Lambda.LFunc CoreLParams}
    (h : base[n]? = some fn) :
    (p.factoryBeforeProcedure procName base)[n]? = some fn := by
  unfold Program.factoryBeforeProcedure
  generalize p.declsBeforeProcedure procName = ds
  induction ds generalizing base with
  | nil => exact h
  | cons d rest ih => exact ih (Decl.addToRuntimeFactory_getElem?_of_some d h)

/-- **Built-ins stay visible.** The factory visible to a procedure resolves every name of
    `Core.Factory` as `Core.Factory` does, whatever the program declares before the procedure:
    declarations only add functions under new names. -/
theorem Program.factoryBeforeProcedure_getElem?_of_core (p : Program) (procName : String)
    {n : String} {fn : Lambda.LFunc CoreLParams} (h : Core.Factory[n]? = some fn) :
    (p.factoryBeforeProcedure procName)[n]? = some fn :=
  Program.factoryBeforeProcedure_getElem?_of_base p procName h

/-- **A function declaration extends the factory**, when the function is not a constructor
    (`Lambda.FactoryG.Extends`). -/
theorem Decl.extends_addToRuntimeFactory_func (F : Lambda.Factory CoreLParams) (f : Function)
    (md : Imperative.MetaData Expression) (h : f.isConstr = Bool.false) :
    F.Extends ((Decl.func f md).addToRuntimeFactory F) :=
  Lambda.FactoryG.Extends.pushIfNew h

/-- **The factory visible to a later procedure extends the one visible to an earlier one**,
    when the declarations between them extend every factory (`Lambda.FactoryG.Extends`), as a
    declaration of a function that is not a constructor does
    (`Decl.extends_addToRuntimeFactory_func`). -/
theorem Program.factoryBeforeProcedure_extends {p : Program} {callee caller : String}
    {ds : List Decl} {base : Lambda.Factory CoreLParams}
    (hds : p.declsBeforeProcedure caller = p.declsBeforeProcedure callee ++ ds)
    (hext : ∀ d ∈ ds, ∀ F : Lambda.Factory CoreLParams, F.Extends (d.addToRuntimeFactory F)) :
    (p.factoryBeforeProcedure callee base).Extends (p.factoryBeforeProcedure caller base) := by
  unfold Program.factoryBeforeProcedure
  rw [hds, List.foldl_append]
  generalize (p.declsBeforeProcedure callee).foldl Decl.addToRuntimeFactory base = F
  clear hds
  induction ds generalizing F with
  | nil => exact .refl F
  | cons d ds ih =>
    exact (hext d (.head _) F).trans (ih (fun d' hd' => hext d' (.tail _ hd')) _)

/-- **The declarations before `q` are those the verifier gives it.** If `q` is the first
    procedure of `p` with its name, the declarations before it are
    `p.declsBeforeProcedure`, the prefix the entry semantics uses for `q`. -/
theorem Program.declsBeforeProcedure_eq {p : Program} {pre post : List Decl} {q : Procedure}
    {md : Imperative.MetaData Expression} (hd : p.decls = pre ++ Decl.proc q md :: post)
    (hfirst : ∀ q' md', Decl.proc q' md' ∈ pre → q'.header.name.name ≠ q.header.name.name) :
    p.declsBeforeProcedure q.header.name.name = pre := by
  unfold Program.declsBeforeProcedure
  rw [hd, List.takeWhile_append_of_pos]
  · simp
  · intro d hdm
    cases d with
    | proc q' md' => simpa using hfirst q' md' hdm
    | _ => rfl

/-- A declaration `Program.find?` returns is one of the program's declarations. -/
theorem Program.find?_mem {p : Program} {k : DeclKind} {x : Expression.Ident} {d : Decl}
    (h : p.find? k x = some d) : d ∈ p.decls := by
  simp only [find?] at h
  generalize p.decls = decls at h
  induction decls with
  | nil => simp [Program.find?.go] at h
  | cons e rest ih =>
    unfold Program.find?.go at h
    split at h
    · cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

/-- Dropping declarations of other kinds than `k` does not change a scan for kind `k`. -/
private theorem Program.find?_go_filter {k : DeclKind} {x : Expression.Ident} {q : Decl → Bool}
    (decls : Decls) (hq : ∀ d ∈ decls, d.kind = k → q d = true) :
    Program.find?.go k x (decls.filter q) = Program.find?.go k x decls := by
  induction decls with
  | nil => rfl
  | cons d ds ih =>
    have ih := ih fun e he => hq e (List.mem_cons_of_mem _ he)
    rw [Program.find?_go_cons]
    by_cases hd : q d = true
    · rw [List.filter_cons_of_pos hd, Program.find?_go_cons, ih]
    · have hk : d.kind ≠ k := fun hk => hd (hq d List.mem_cons_self hk)
      rw [List.filter_cons_of_neg hd, ih, ite_eq_right (by simp [hk])]

/-- Procedure lookup reads only the procedures of a program. -/
private theorem Program.Procedure.find?_eq_procs (P : Program) (x : Expression.Ident) :
    Program.Procedure.find? P x =
      Program.Procedure.find? { decls := P.decls.filter Decl.isProc } x := by
  have hq : ∀ d ∈ P.decls, d.kind = .proc → Decl.isProc d = true := fun d _ hk => by
    unfold Decl.isProc; rw [hk]; rfl
  rw [Program.Procedure.find?_eq_go, Program.Procedure.find?_eq_go]
  exact (congrArg (·.bind Decl.getProc?) (Program.find?_go_filter P.decls hq)).symm

/-- Two programs with the same procedures, in the same order, look procedures up alike. -/
theorem Program.Procedure.find?_of_procs_eq {P P' : Program}
    (h : P'.decls.filter Decl.isProc = P.decls.filter Decl.isProc) (x : Expression.Ident) :
    Program.Procedure.find? P' x = Program.Procedure.find? P x := by
  rw [Program.Procedure.find?_eq_procs P', Program.Procedure.find?_eq_procs P, h]

/-- Two programs with the same procedures, in the same order, have the same calls. -/
theorem Program.callSites_of_procs_eq {P P' : Program}
    (h : P'.decls.filter Decl.isProc = P.decls.filter Decl.isProc) :
    P'.callSites = P.callSites := by
  have hprocs : ∀ ds : List Decl, ds.flatMap Decl.callSites =
      (ds.filter Decl.isProc).flatMap Decl.callSites := by
    intro ds
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      by_cases hd : d.isProc = true
      · simp [List.filter_cons_of_pos hd, ih]
      · rw [List.filter_cons_of_neg hd, List.flatMap_cons, ← ih]
        cases d <;> simp_all [Decl.isProc, Decl.kind, Decl.callSites]
  simp only [Program.callSites]
  rw [hprocs P'.decls, hprocs P.decls, h]

/-- Dropping declarations that are not procedures keeps the procedures, in order. -/
theorem Decl.filter_isProc_filter {q : Decl → Bool} {ds : List Decl}
    (hq : ∀ d ∈ ds, d.kind = .proc → q d = true) :
    (ds.filter q).filter Decl.isProc = ds.filter Decl.isProc := by
  rw [List.filter_filter]
  exact List.filter_congr fun d hd => by
    by_cases hk : d.kind = .proc
    · simp [Decl.isProc, hk, hq d hd hk]
    · simp [Decl.isProc, hk]

/-- A list of declarations none of which is a procedure has no procedures. -/
theorem Decl.filter_isProc_eq_nil {ds : List Decl} (h : ∀ d ∈ ds, d.isProc = false) :
    ds.filter Decl.isProc = [] :=
  List.filter_eq_nil_iff.mpr fun d hd => by simp [h d hd]

/-! ### Checks on the functions a program declares -/

/-- `noPrecondsFromFuncs` asks of each declared function that it has no precondition. -/
theorem Program.noFuncPreconditions_eq_funcsAll (p : Program) :
    p.noFuncPreconditions = p.funcsAll (·.preconditions.isEmpty) := by
  unfold Program.noFuncPreconditions Program.funcsAll
  congr 1; funext d; cases d <;> simp [Decl.funcs]

/-- `noPolymorphicFunctions` asks of each declared function that it has no type parameter. -/
theorem Program.noPolymorphicFunctions_eq_funcsAll (p : Program) :
    p.noPolymorphicFunctions = p.funcsAll (·.typeArgs.isEmpty) := by
  unfold Program.noPolymorphicFunctions Program.funcsAll
  congr 1; funext d; cases d <;> simp [Decl.funcs]

/-- A check every function of `p` passes holds of every function of `p'` that passes it itself
    or agrees with some function of `p` on it. -/
theorem Program.funcsAll_of_funcs {c : Function → Bool} {p p' : Program}
    (h : ∀ d' ∈ p'.decls, ∀ f' ∈ d'.funcs,
      c f' = true ∨ ∃ d ∈ p.decls, ∃ f ∈ d.funcs, c f' = c f)
    (hp : p.funcsAll c = true) : p'.funcsAll c = true := by
  simp only [Program.funcsAll, List.all_eq_true] at hp ⊢
  intro d' hd' f' hf'
  rcases h d' hd' f' hf' with h | ⟨d, hd, f, hf, hc⟩
  · exact h
  · exact hc.trans (hp d hd f hf)

/-- If some procedure of `p` has structured body `ss`, `p.procNameOfBody? ss` is the name
    of a procedure of `p` whose structured body is `ss`. -/
theorem Program.procNameOfBody?_of_mem {p : Program} {proc : Procedure}
    {md : Imperative.MetaData Expression} {ss : List Statement}
    (hmem : Decl.proc proc md ∈ p.decls) (hb : proc.body = .structured ss opq) :
    ∃ q md' opq', p.procNameOfBody? ss = some q.header.name.1 ∧ Decl.proc q md' ∈ p.decls ∧
      q.body = .structured ss opq' := by
  obtain ⟨n, hname⟩ := Option.isSome_iff_exists.1 (List.findSome?_isSome_iff.2 ⟨_, hmem,
    by simp [hb]⟩ : (p.procNameOfBody? ss).isSome)
  obtain ⟨pre, d, post, hsplit, hd, -⟩ := List.findSome?_eq_some_iff.1 hname
  split at hd <;> try simp only [reduceCtorEq] at hd
  rename_i q md'
  split at hd <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at hd
  obtain ⟨rfl, rfl⟩ := hd
  exact ⟨q, md', _, hname, hsplit ▸ by simp, ‹_›⟩

/-- The number of procedures named `n` in `l` is the number of times `n` occurs among the
    procedure names of `l` (`Decl.procName?`). -/
theorem Decl.filter_isProcNamed_length (n : String) :
    ∀ l : List Decl, (l.filter (Decl.isProcNamed n)).length = (l.filterMap Decl.procName?).count n
  | [] => rfl
  | d :: l => by
    cases d <;> simp only [Decl.procName?, Decl.isProcNamed, List.filter_cons, List.count_cons,
      List.filterMap_cons, beq_iff_eq] <;> grind [Decl.filter_isProcNamed_length n l]

/-- `p` has unique procedure names exactly when its procedure names have no duplicates. -/
theorem Program.procNamesUnique_iff (p : Program) :
    p.ProcNamesUnique ↔ (p.decls.filterMap Decl.procName?).Nodup := by
  simp only [Program.ProcNamesUnique, Decl.filter_isProcNamed_length, List.nodup_iff_count]

/-- `Program.procNameOfBody?` is `Program.procNameOfBodyPtr?`, which the compiler runs in its
    place. -/
@[csimp] theorem Program.procNameOfBody?_eq_ptr :
    @Program.procNameOfBody? = @Program.procNameOfBodyPtr? := by
  funext p ss
  simp only [Program.procNameOfBody?, Program.procNameOfBodyPtr?]
  congr
  funext d
  cases d <;> try rfl
  rename_i q _
  simp only
  cases q.body with
  | structured b _ =>
    by_cases h : b = ss
    · simp [h, ptrFastEq_self]
    · simp [h, show ptrFastEq b ss = false from Bool.eq_false_iff.2 (h ∘ ptrFastEq_eq)]
  | cfg _ _ => rfl
  | abstract => rfl

/-- A procedure `Program.Procedure.find?` finds is the procedure of the name, and back. -/
theorem Program.Procedure.find?_iff_findProcByString? {p : Program} {n : String}
    {proc : Procedure} :
    Program.Procedure.find? p ⟨n, ()⟩ = some proc ↔ p.findProcByString? n = some proc := by
  unfold Program.Procedure.find? Program.findProcByString?
  split
  · rename_i hd
    simp [hd]
  · rename_i d hd
    simp only [hd, Option.bind_some]
    have hk := Program.find?_kind hd
    cases d <;> simp_all [Decl.getProc?, Decl.getProc, Decl.kind]

/-! ## Programs whose procedures differ only in their bodies -/

/-- A declaration list is alike itself. -/
theorem Decls.Alike.refl (ds : List Decl) : Decls.Alike ds ds :=
  ⟨rfl, fun _ _ _ h h' => .inl (Option.some.inj (h'.symm.trans h))⟩

/-- Replacing a declaration by one alike the original's keeps the lists alike. -/
theorem Decls.Alike.set {ds ds' : List Decl} (h : Decls.Alike ds ds') {j : Nat} {d : Decl}
    (hj : ∀ d₀, ds[j]? = some d₀ → Decl.Alike d₀ d) : Decls.Alike ds (ds'.set j d) := by
  refine ⟨by simp [h.1], fun k e e' he he' => ?_⟩
  rw [List.getElem?_set] at he'
  split at he'
  · rename_i hjk
    subst hjk
    split at he'
    · cases he'; exact hj e he
    · cases he'
  · exact h.2 k e e' he he'

/-- Alike declarations have the same kind and name. -/
theorem Decl.Alike.kind_name {d d' : Decl} (h : Decl.Alike d d') :
    d'.kind = d.kind ∧ d'.name = d.name := by
  rcases h with rfl | ⟨proc, md, b, rfl, rfl, -⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- Being alike is symmetric. -/
theorem Decl.Alike.symm {d d' : Decl} (h : Decl.Alike d d') : Decl.Alike d' d := by
  rcases h with rfl | ⟨proc, md, b, rfl, rfl, hb⟩
  · exact .inl rfl
  · exact .inr ⟨{ proc with body := b }, md, proc.body, rfl, rfl, hb.symm⟩

/-- Being alike is symmetric. -/
theorem Decls.Alike.symm {ds ds' : List Decl} (h : Decls.Alike ds ds') : Decls.Alike ds' ds :=
  ⟨h.1.symm, fun j d d' hd hd' => (h.2 j d' d hd' hd).symm⟩

/-- Lists related position by position by a relation implying `Decl.Alike` are alike. -/
theorem Decls.Alike.of_rel₂ {R : Decl → Decl → Prop} (hR : ∀ d d', R d d' → Decl.Alike d d') :
    ∀ {ds ds' : List Decl}, List.Rel₂ R ds ds' → Decls.Alike ds ds'
  | [], [], .nil => Decls.Alike.refl []
  | _ :: _, _ :: _, .cons hd hr =>
    have h := Decls.Alike.of_rel₂ hR hr
    ⟨by simp [h.1], fun j a b ha hb => by
      cases j with
      | zero => cases ha; cases hb; exact hR _ _ hd
      | succ j => exact h.2 j a b ha hb⟩

/-- A procedure with a structured body `ss` is related by `Decl.BodyRel R` to the procedures
    with a body `ss'` such that `R ss ss'`. -/
theorem Decl.BodyRel.structured_iff {R : Statements → Statements → Prop} {proc : Procedure}
    {md : Imperative.MetaData Expression} {ss : Statements} {opq : Bool}
    (hb : proc.body = .structured ss opq) {d' : Decl} :
    Decl.BodyRel R (.proc proc md) d' ↔
      ∃ ss', R ss ss' ∧ d' = .proc { proc with body := .structured ss' opq } md := by
  simp only [Decl.BodyRel, hb]

/-- A procedure with a CFG body is related by `Decl.BodyRel R` only to itself. -/
theorem Decl.BodyRel.cfg_iff {R : Statements → Statements → Prop} {proc : Procedure}
    {md : Imperative.MetaData Expression} {g : Imperative.DetCFG Expression Command} {opq : Bool}
    (hb : proc.body = .cfg g opq) {d' : Decl} :
    Decl.BodyRel R (.proc proc md) d' ↔ d' = .proc proc md := by
  simp only [Decl.BodyRel, hb]

/-- An abstract procedure is related by `Decl.BodyRel R` only to itself. -/
theorem Decl.BodyRel.abstract_iff {R : Statements → Statements → Prop} {proc : Procedure}
    {md : Imperative.MetaData Expression} (hb : proc.body = .abstract) {d' : Decl} :
    Decl.BodyRel R (.proc proc md) d' ↔ d' = .proc proc md := by
  simp only [Decl.BodyRel, hb]

/-- Every declaration list is related to itself by `Decl.BodyRel R` when `R` is reflexive. -/
theorem Decl.BodyRel.refl {R : Statements → Statements → Prop} (hR : ∀ ss, R ss ss) :
    ∀ ds : List Decl, List.Rel₂ (Decl.BodyRel R) ds ds
  | [] => .nil
  | d :: ds => .cons (by
      cases d
      case proc proc md =>
        cases hb : proc.body
        · exact (Decl.BodyRel.structured_iff hb).2 ⟨_, hR _, by rw [← hb]⟩
        · exact (Decl.BodyRel.cfg_iff hb).2 rfl
        · exact (Decl.BodyRel.abstract_iff hb).2 rfl
      all_goals rfl) (Decl.BodyRel.refl hR ds)

/-- Declarations related by `Decl.BodyRel` are alike: a procedure gets another body of the same
    opacity, and every other declaration is kept. -/
theorem Decl.BodyRel.alike {R : Statements → Statements → Prop} {d d' : Decl}
    (h : Decl.BodyRel R d d') : Decl.Alike d d' := by
  cases d
  case proc proc md =>
    cases hb : proc.body <;> simp only [Decl.BodyRel, hb] at h
    · obtain ⟨ss', -, rfl⟩ := h
      exact .inr ⟨proc, md, _, rfl, rfl, by rw [hb]; rfl⟩
    all_goals exact .inl h
  all_goals exact .inl h

/-- Alike lists are related position by position by `Decl.Alike`. -/
theorem Decls.Alike.rel₂ : ∀ {ds ds' : List Decl}, Decls.Alike ds ds' →
    List.Rel₂ Decl.Alike ds ds'
  | [], [], _ => .nil
  | [], _ :: _, h => absurd h.1 (by simp)
  | _ :: _, [], h => absurd h.1 (by simp)
  | d :: ds, d' :: ds', h =>
    .cons (h.2 0 d d' rfl rfl)
      (Decls.Alike.rel₂ ⟨by simpa using h.1, fun j a b ha hb => h.2 (j + 1) a b ha hb⟩)

/-- If the declaration search `find?.go` finds `d'` in `ds'`, it finds in the alike list `ds` a
    declaration alike to `d'`. -/
private theorem Program.find?_go_alike {k : DeclKind} {x : Expression.Ident} :
    ∀ (ds ds' : List Decl), Decls.Alike ds ds' → ∀ d', Program.find?.go k x ds' = some d' →
      ∃ d, Program.find?.go k x ds = some d ∧ Decl.Alike d d'
  | [], [], _, d', h => by simp [Program.find?_go_nil] at h
  | [], _ :: _, h, _, _ => by simp [Decls.Alike] at h
  | _ :: _, [], h, _, _ => by simp [Decls.Alike] at h
  | e :: es, e' :: es', h, d', hf => by
    have he : Decl.Alike e e' := h.2 0 e e' rfl rfl
    have hes : Decls.Alike es es' :=
      ⟨by simpa using h.1, fun j a b ha hb => h.2 (j + 1) a b ha hb⟩
    obtain ⟨hk, hn⟩ := he.kind_name
    rw [Program.find?_go_cons] at hf ⊢
    rw [hk, hn] at hf
    split at hf
    · cases hf; rw [ite_eq_left (by assumption)]; exact ⟨e, rfl, he⟩
    · rw [ite_eq_right (by assumption)]; exact Program.find?_go_alike es es' hes d' hf

/-- A procedure of a program whose declarations are alike those of `p` is a procedure of `p`
    with another body of the same opacity. -/
theorem Program.Procedure.find?_alike {p : Program} {ds : List Decl} (h : Decls.Alike p.decls ds)
    {n : Expression.Ident} {proc₁ : Procedure}
    (hf : Program.Procedure.find? { p with decls := ds } n = some proc₁) :
    ∃ proc₀ b, Program.Procedure.find? p n = some proc₀ ∧
      proc₁ = { proc₀ with body := b } ∧ b.isOpaque = proc₀.body.isOpaque := by
  rw [Program.Procedure.find?_eq_go] at hf ⊢
  obtain ⟨d', hd', hp⟩ := Option.bind_eq_some_iff.mp hf
  obtain ⟨d, hd, hal⟩ := Program.find?_go_alike _ _ h d' hd'
  rw [hd]
  rcases hal with rfl | ⟨proc, md, b, rfl, rfl, hb⟩
  · exact ⟨proc₁, proc₁.body, hp, rfl, rfl⟩
  · simp only [Decl.getProc?, Option.some.injEq] at hp
    subst hp
    exact ⟨proc, b, rfl, rfl, hb⟩

/-- A procedure of `p` is, with another body of the same opacity, a procedure of any program
    whose declarations are alike those of `p`. -/
theorem Program.Procedure.find?_of_alike {p p' : Program} (h : Decls.Alike p.decls p'.decls)
    {n : Expression.Ident} {proc : Procedure} (hf : Program.Procedure.find? p n = some proc) :
    ∃ proc' b, Program.Procedure.find? p' n = some proc' ∧
      proc = { proc' with body := b } ∧ b.isOpaque = proc'.body.isOpaque := by
  refine Program.Procedure.find?_alike (p := p') (ds := p.decls) h.symm ?_
  rw [Program.Procedure.find?_eq_go] at hf ⊢
  exact hf

/-- Alike declarations add the same functions to a factory. -/
private theorem Decl.Alike.addToRuntimeFactory {d d' : Decl} (h : Decl.Alike d d')
    (F : Lambda.Factory CoreLParams) : d'.addToRuntimeFactory F = d.addToRuntimeFactory F := by
  rcases h with rfl | ⟨proc, md, b, rfl, rfl, -⟩ <;> rfl

/-- The declarations before the procedure named `f` in lists alike position by position are
    alike position by position. -/
theorem Program.declsBeforeProcedure_rel₂_of_alike {p p' : Program}
    (h : List.Rel₂ Decl.Alike p.decls p'.decls) (f : String) :
    List.Rel₂ Decl.Alike (p.declsBeforeProcedure f) (p'.declsBeforeProcedure f) := by
  simp only [Program.declsBeforeProcedure]
  generalize p.decls = ds at h
  generalize p'.decls = ds' at h
  induction h with
  | nil => exact .nil
  | @cons d d' _ _ hd _ ih =>
    rcases hd with rfl | ⟨proc, md, b, rfl, rfl, hb⟩
    · simp only [List.takeWhile_cons]
      repeat' split
      all_goals first | exact .cons (.inl rfl) ih | exact .nil
    · simp only [List.takeWhile_cons]
      split
      · exact .cons (.inr ⟨proc, md, b, rfl, rfl, hb⟩) ih
      · exact .nil

/-- Programs whose declarations are alike position by position (only procedure bodies differ)
    give a procedure the same visible factory over every base factory. -/
theorem Program.factoryBeforeProcedure_of_alike {p p' : Program}
    {base : Lambda.Factory CoreLParams} (h : Decls.Alike p.decls p'.decls) (f : String) :
    p'.factoryBeforeProcedure f base = p.factoryBeforeProcedure f base := by
  simp only [Program.factoryBeforeProcedure]
  have hr := Program.declsBeforeProcedure_rel₂_of_alike h.rel₂ f
  generalize p.declsBeforeProcedure f = ds at hr
  generalize p'.declsBeforeProcedure f = ds' at hr
  generalize base = F
  induction hr generalizing F with
  | nil => rfl
  | cons hd _ ih => simp only [List.foldl_cons, hd.addToRuntimeFactory, ih]

/-- A procedure named `f` in a program whose declarations are alike those of `p` names a
    procedure of `p`. -/
theorem Program.findProcByString?_of_alike {p p' : Program} (h : Decls.Alike p.decls p'.decls)
    {f : String} {q : Procedure} (hf : p'.findProcByString? f = some q) :
    ∃ proc, p.findProcByString? f = some proc := by
  have hf' : Program.Procedure.find? { p with decls := p'.decls } ⟨f, ()⟩ = some q := by
    rw [Program.Procedure.find?_eq_go]
    rw [← Program.Procedure.find?_iff_findProcByString?, Program.Procedure.find?_eq_go] at hf
    exact hf
  obtain ⟨proc, -, hp, -⟩ := Program.Procedure.find?_alike h hf'
  exact ⟨proc, Program.Procedure.find?_iff_findProcByString?.1 hp⟩

/-- When the declarations of `p'` are those of `p` with structured procedure bodies replaced
    by `R`-related ones (`Decl.BodyRel R`), a procedure of `p` named `f` with a structured body
    `ss` is, in `p'`, the procedure with a body `ss'` such that `R ss ss'`. -/
theorem Program.findProcByString?_of_bodyRel {R : Statements → Statements → Prop}
    {p p' : Program} (h : List.Rel₂ (Decl.BodyRel R) p.decls p'.decls) {f : String}
    {proc : Procedure} {ss : Statements} {opq : Bool}
    (hf : p.findProcByString? f = some proc) (hb : proc.body = .structured ss opq) :
    ∃ ss', R ss ss' ∧
      p'.findProcByString? f = some { proc with body := .structured ss' opq } := by
  simp only [Program.findProcByString?, Program.find?] at hf ⊢
  generalize p.decls = ds at h hf
  generalize p'.decls = ds' at h
  induction h with
  | nil => simp [Program.find?_go_nil] at hf
  | @cons d d' _ _ hd _ ih =>
    have ⟨hk, hn⟩ := hd.alike.kind_name
    rw [Program.find?_go_cons] at hf ⊢
    rw [hk, hn]
    split
    · rename_i hm
      rw [ite_eq_left hm] at hf
      simp only [Option.bind_some] at hf ⊢
      cases d
      case proc q md =>
        simp only [Decl.getProc?, Option.some.injEq] at hf
        subst hf
        obtain ⟨ss', hss, rfl⟩ := (Decl.BodyRel.structured_iff hb).1 hd
        exact ⟨ss', hss, rfl⟩
      all_goals simp [Decl.getProc?] at hf
    · rename_i hm
      rw [ite_eq_right hm] at hf
      exact ih hf

/-! ### The functions a declaration adds to a runtime factory -/

/-- The functions a declaration contributes to a runtime factory (`Decl.addToRuntimeFactory`):
    a function, the members of a recursive block, or the functions generated for a datatype
    block. -/
@[expose] def declFns : Decl → List (Lambda.LFunc CoreLParams)
  | .func f _ => [f.toLFunc]
  | .recFuncBlock fs _ => fs.map (·.toLFunc)
  | .type (.data block) _ =>
    match Lambda.genBlockFactory (T := CoreLParams) block with
    | .ok fs => fs.toArray.toList
    | .error _ => []
  | _ => []

/-- Adding a declaration to a runtime factory is pushing, in order, the functions it
    contributes. -/
theorem Decl.addToRuntimeFactory_eq (F : Lambda.Factory CoreLParams) (d : Decl) :
    d.addToRuntimeFactory F = (declFns d).foldl Lambda.FactoryG.pushIfNew F := by
  cases d with
  | type t md =>
    cases t with
    | data block =>
      simp only [Decl.addToRuntimeFactory, declFns]
      split <;> rename_i heq <;> simp only [heq, Lambda.FactoryG.append, List.foldl_nil,
          Array.foldl_toList]
    | _ => rfl
  | func f md => rfl
  | recFuncBlock fs md =>
    simp [Decl.addToRuntimeFactory, Decl.addFunctionsToFactory, declFns, List.foldl_map]
  | _ => rfl

/-- A function of a factory extended with declarations is one of the factory's or one a
    declaration contributes. -/
theorem mem_foldl_addToRuntimeFactory :
    ∀ (ds : List Decl) (F : Lambda.Factory CoreLParams) (g : Lambda.LFunc CoreLParams),
      g ∈ (ds.foldl Decl.addToRuntimeFactory F).toArray →
        g ∈ F.toArray ∨ ∃ d ∈ ds, g ∈ declFns d
  | [], _, _, h => .inl h
  | d :: ds, F, g, h => by
    rcases mem_foldl_addToRuntimeFactory ds _ g h with h | ⟨d', hd', hc⟩
    · rw [Decl.addToRuntimeFactory_eq] at h
      rcases Lambda.FactoryG.mem_foldl_pushIfNew _ _ _ h with h' | h'
      · exact .inl h'
      · exact .inr ⟨d, List.mem_cons_self, h'⟩
    · exact .inr ⟨d', List.mem_cons_of_mem _ hd', hc⟩

/-! ## Finding a procedure -/

section FindProc

/-- A Core identifier is the identifier with its name and the unit metadata. -/
theorem coreIdent_eta (x : CoreIdent) : x = ⟨x.name, ()⟩ := by cases x; rfl

/-- **The procedure `findProcByString?` finds follows the declarations before it.** -/
theorem Program.findProcByString?_decomp {p : Program} {f : String} {q : Procedure}
    (h : p.findProcByString? f = some q) :
    ∃ md post, p.decls = p.declsBeforeProcedure f ++ .proc q md :: post ∧
      q.header.name = ⟨f, ()⟩ := by
  unfold Program.findProcByString? Program.find? at h
  unfold Program.declsBeforeProcedure
  generalize p.decls = ds at h ⊢
  induction ds with
  | nil => simp [Program.find?.go] at h
  | cons d ds ih =>
    rw [Program.find?_go_cons] at h
    cases d with
    | proc q' md' =>
      by_cases hq : q'.header.name = ⟨f, ()⟩
      · simp only [Decl.kind, Decl.name, hq, beq_self_eq_true, Bool.and_self, ↓reduceIte,
          Option.bind_some, Decl.getProc?, Option.some.injEq] at h
        subst h
        refine ⟨md', ds, ?_, hq⟩
        simp [hq]
      · have hne : (q'.header.name == (⟨f, ()⟩ : CoreIdent)) = false := by
          simpa using hq
        simp only [Decl.kind, Decl.name, hne, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte] at h
        obtain ⟨md, post, hds, hn⟩ := ih h
        refine ⟨md, post, ?_, hn⟩
        have hp : (q'.header.name.name != f) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro he
          exact hq (by rw [coreIdent_eta q'.header.name, he])
        rw [List.takeWhile_cons_of_pos (by exact hp), List.cons_append, ← hds]
    | _ =>
      simp only [Decl.kind] at h
      obtain ⟨md, post, hds, hn⟩ := ih h
      exact ⟨md, post, by rw [List.takeWhile_cons_of_pos rfl, List.cons_append, ← hds], hn⟩

/-- **The first procedure of a name is the one `findProcByString?` finds.** -/
theorem Program.findProcByString?_of_decomp {p : Program} {pre post : List Decl} {q : Procedure}
    {md : Imperative.MetaData Expression} (hd : p.decls = pre ++ .proc q md :: post)
    (hfirst : ∀ q' md', Decl.proc q' md' ∈ pre → q'.header.name.name ≠ q.header.name.name) :
    p.findProcByString? q.header.name.name = some q := by
  unfold Program.findProcByString? Program.find?
  rw [hd]
  clear hd
  induction pre with
  | nil =>
    rw [List.nil_append, Program.find?_go_cons]
    simp [Decl.kind, Decl.name, ← coreIdent_eta, Decl.getProc?]
  | cons d pre ih =>
    rw [List.cons_append, Program.find?_go_cons]
    have ih' := ih fun q' md' h => hfirst q' md' (List.mem_cons_of_mem _ h)
    cases d with
    | proc q' md' =>
      have hne : (q'.header.name == (⟨q.header.name.name, ()⟩ : CoreIdent)) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro he
        exact hfirst q' md' List.mem_cons_self (by rw [he])
      simp only [Decl.kind, Decl.name, hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact ih'
    | _ =>
      simp only [Decl.kind]
      exact ih'

/-- A procedure a program declares gives one `findProcByString?` finds under its name. -/
theorem Program.exists_findProcByString?_of_mem {p : Program} {q : Procedure}
    {md : Imperative.MetaData Expression} (h : Decl.proc q md ∈ p.decls) :
    ∃ q0, p.findProcByString? q.header.name.name = some q0 := by
  unfold Program.findProcByString? Program.find?
  generalize p.decls = ds at h
  induction ds with
  | nil => cases h
  | cons d ds ih =>
    rw [Program.find?_go_cons]
    by_cases hd : (d.kind == .proc && d.name == (⟨q.header.name.name, ()⟩ : CoreIdent)) = true
    · simp only [hd, ↓reduceIte]
      cases d with
      | proc q0 md0 => exact ⟨q0, rfl⟩
      | _ => simp [Decl.kind] at hd
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp h with rfl | h
      · simp [Decl.kind, Decl.name, ← coreIdent_eta] at hd
      · exact ih h

end FindProc

end Core

end -- public section
