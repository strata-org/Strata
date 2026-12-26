/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicit.HeapExplicit
public import Std.Data.HashMap
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicit

/-! # The static check that a program is typed

A run of the relation keeps every variable at a value of its declared type only when the program
declares each name at one type, calls procedures with arguments and targets of their types, and
throws only references; the relation itself does not type a call's arguments. `ProgTyped` decides
that, so that a pass whose soundness needs typed runs can check it on its input.

`progTypedFast` decides `ProgTyped` with the declared types of each body and the procedures in
hash maps (`HeapExplicit.declTyMap`, `HeapExplicit.procMap`), built once; the compiler runs it in
place of `ProgTyped` (`ProgTyped_eq_fast`).
-/

namespace Cortex.Sem

open Imperative Lambda Cortex.HeapExplicit

public section

/-- Every `throw` of the body `b` of `p` throws an expression that type-checks at `Ref`
(`refTyped`). -/
def throwsTyped (Γ : UnorderedProgram) (p : Procedure) (b : Body) : Bool :=
  b.cfg.blocks.all fun (_, blk) => blk.cmds.all fun
    | .throw o _ => refTyped Γ p b o
    | _ => true

/-- The program `Γ` is typed: every procedure body declares each name at one type once erased
(`namesTyped`), makes only well-typed calls (`callsTyped`), and throws only references
(`throwsTyped`). -/
def ProgTyped (Γ : UnorderedProgram) : Bool :=
  Γ.procedures.all fun p => p.body.all fun b =>
    namesTyped Γ p b && callsTyped Γ p b && throwsTyped Γ p b

/-- `throwsTyped` with the declared types `dt`. -/
def throwsTypedBy (Γ : UnorderedProgram) (dt : String → Option LTy) (b : Body) : Bool :=
  b.cfg.blocks.all fun (_, blk) => blk.cmds.all fun
    | .throw o _ => refTypedBy Γ dt o
    | _ => true

/-- The body `b` of `p` is typed as `ProgTyped` requires (`namesTyped`, `callsTyped`,
`throwsTyped`), read with the declared types of `declTyMap`, built once for the body, and the
procedures `fp`. -/
def bodyTypedBy (Γ : UnorderedProgram) (fp : ProcName → Option Procedure) (p : Procedure)
    (b : Body) : Bool :=
  let m := declTyMap Γ p b
  let dt := fun n => m[n]?
  namesTypedBy Γ dt p b && callsTypedBy Γ dt fp b && throwsTypedBy Γ dt b

/-- `ProgTyped` with each body's declared types in a hash map (`declTyMap`) and the procedures in
another (`procMap`), each built once, so that the check takes time linear in the program rather
than a scan of the body per name and of the procedures per call. -/
def progTypedFast (Γ : UnorderedProgram) : Bool :=
  let pm := procMap Γ
  Γ.procedures.all fun p => p.body.all (bodyTypedBy Γ (fun n => pm[n]?) p)

/-- `progTypedFast` decides `ProgTyped`. Through `@[csimp]` the compiler runs it, while proofs
keep `ProgTyped`. Public because `@[csimp]` requires it. -/
@[csimp] theorem ProgTyped_eq_fast : @ProgTyped = @progTypedFast := by
  funext Γ
  have hp : (fun n => (procMap Γ)[n]?) = Γ.findProcedure? := funext (procMap_getElem? Γ)
  have hd : ∀ p b, (fun n => (declTyMap Γ p b)[n]?) = declTyOf Γ p b :=
    fun p b => funext (declTyMap_getElem? Γ p b)
  have hb : ∀ p b, bodyTypedBy Γ Γ.findProcedure? p b =
      (namesTyped Γ p b && callsTyped Γ p b && throwsTyped Γ p b) := fun p b => by
    show (namesTypedBy Γ (fun n => (declTyMap Γ p b)[n]?) p b && _ && _) = _
    rw [hd]
    rfl
  simp only [ProgTyped, progTypedFast, hp]
  congr 1
  funext p
  congr 1
  funext b
  exact (hb p b).symm

end -- public section

end Cortex.Sem
