/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapFactory
public import Strata.Languages.Cortex.HeapDefaults
public import Strata.Languages.Cortex.HeapStateProps
import Strata.Languages.Core.InterpreterReach
import Strata.Util.ListUtilsProps
import all Strata.Languages.Cortex.HeapDefaults
import all Strata.Languages.Cortex.Module

/-! # The default values of new objects and arrays denote

Every default value `defaultOf` and `elemDefault` give is a literal, `noObject` or a
nullary constructor of a datatype without type arguments. Under `NoObjectDenotes F` and
`NullaryCtorsDenote prog F` each denotes a value under `F` (`defaultOf_denotes`,
`elemDefault_denotes`), and so does every value a new object (`newObject_all`) or a new array
(`newArrayObject_all`) holds.
-/

namespace Cortex

open Lambda Imperative

public section

variable {prog : UnorderedProgram} {F : Core.Expression.Factory}

/-- A primitive literal of a type the interpreter's defaults use denotes a value. -/
private theorem const_denotes {m} {c : LConst} (hc : c.wt = true) (hp : c.isPrimitive = true) :
    ∃ v, InterpLang.Denotes (P := CortexExpression) F (.const m c : Expr) v :=
  ⟨_, (Core.denotes_const_iff hc (LConst.ctorsIn_of_isPrimitive F.factory hp)).2 rfl⟩

/-- Every default `defaultOfFuel` gives denotes a value under `F`. It assumes that `noObject`
denotes a value under `F` (`NoObjectDenotes F`) and that so does every nullary constructor of a
datatype of `prog` without type arguments (`NullaryCtorsDenote prog F`). -/
private theorem defaultOfFuel_denotes (hno : NoObjectDenotes F) (hctors : NullaryCtorsDenote prog F) :
    ∀ (fuel : Nat) (ty : Core.Expression.Ty) (e : Expr), defaultOfFuel prog fuel ty = .ok e →
      ∃ v, InterpLang.Denotes (P := CortexExpression) F e v
  | 0, ty, e, h => by simp only [defaultOfFuel, reduceCtorEq] at h
  | fuel + 1, ty, e, h => by
    simp only [defaultOfFuel] at h
    split at h
    · cases h; exact hno
    · split at h
      · cases h; exact const_denotes rfl rfl
      · cases h; exact const_denotes rfl rfl
      · cases h; exact const_denotes rfl rfl
      · cases h; exact const_denotes rfl rfl
      · cases h; exact const_denotes rfl rfl
      · cases h; exact const_denotes rfl rfl
      · cases h; exact const_denotes rfl rfl
      · cases h; exact const_denotes rfl rfl
      · cases h; exact const_denotes rfl rfl
      · rename_i n _ _ _ _ _ _ _ _ _
        split at h
        · exact defaultOfFuel_denotes hno hctors fuel _ e h
        · split at h
          · rename_i d hd
            split at h
            · rename_i hargs
              split at h
              · rename_i c hc
                cases h
                have hn : d.name = n := by simpa using List.find?_some hd
                have hca := List.find?_some hc
                subst hn
                exact hctors d (List.mem_of_find?_eq_some hd) c (List.mem_of_find?_eq_some hc)
                  (List.isEmpty_iff.1 hargs) (List.isEmpty_iff.1 hca)
              · cases h
            · cases h
          · cases h
      · cases h

/-- Every default `defaultOf` gives denotes a value under `F`. It assumes that `noObject` denotes a
value under `F` (`NoObjectDenotes F`) and that so does every nullary constructor of a datatype of
`prog` without type arguments (`NullaryCtorsDenote prog F`). -/
theorem defaultOf_denotes (hno : NoObjectDenotes F) (hctors : NullaryCtorsDenote prog F)
    {ty : Core.Expression.Ty} {e : Expr} (h : defaultOf prog ty = .ok e) :
    ∃ v, InterpLang.Denotes (P := CortexExpression) F e v :=
  defaultOfFuel_denotes hno hctors _ ty e h

/-- Every element default `elemDefaultFuel` gives denotes a value under `F`. It assumes that
`noObject` denotes a value under `F` (`NoObjectDenotes F`) and that so does every nullary
constructor of a datatype of `prog` without type arguments (`NullaryCtorsDenote prog F`). -/
private theorem elemDefaultFuel_denotes (hno : NoObjectDenotes F) (hctors : NullaryCtorsDenote prog F) :
    ∀ (fuel : Nat) (ty : Core.Expression.Ty) (e : Expr), elemDefaultFuel prog fuel ty = .ok e →
      ∃ v, InterpLang.Denotes (P := CortexExpression) F e v
  | 0, ty, e, h => by simp only [elemDefaultFuel, reduceCtorEq] at h
  | fuel + 1, ty, e, h => by
    simp only [elemDefaultFuel] at h
    split at h
    · split at h
      · exact defaultOf_denotes hno hctors h
      · split at h
        · exact elemDefaultFuel_denotes hno hctors fuel _ e h
        · exact defaultOf_denotes hno hctors h
    · exact defaultOf_denotes hno hctors h

/-- Every element default `elemDefault` gives denotes a value under `F`. It assumes that `noObject`
denotes a value under `F` (`NoObjectDenotes F`) and that so does every nullary constructor of a
datatype of `prog` without type arguments (`NullaryCtorsDenote prog F`). -/
theorem elemDefault_denotes (hno : NoObjectDenotes F) (hctors : NullaryCtorsDenote prog F)
    {ty : Core.Expression.Ty} {e : Expr} (h : elemDefault prog ty = .ok e) :
    ∃ v, InterpLang.Denotes (P := CortexExpression) F e v :=
  elemDefaultFuel_denotes hno hctors _ ty e h

/-- Every field value of the initial fields of an object denotes a value under `F`. It assumes that
`noObject` denotes a value under `F` (`NoObjectDenotes F`) and that so does every nullary
constructor of a datatype of `prog` without type arguments (`NullaryCtorsDenote prog F`). -/
private theorem initialFields_denotes (hno : NoObjectDenotes F) (hctors : NullaryCtorsDenote prog F)
    (t : LMonoTy) : ∀ r e, (initialFields prog t).lookup r = some e → ∃ v, InterpLang.Denotes (P := CortexExpression) F e v := by
  intro r e hl
  obtain ⟨⟨r', ty⟩, -, hg⟩ := List.mem_filterMap.1 (List.mem_of_lookup_eq_some hl)
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hg
  obtain ⟨d, hd, -, rfl⟩ := hg
  cases hdo : defaultOf prog ty with
  | error => simp [hdo, Except.toOption] at hd
  | ok d' =>
    simp only [hdo, Except.toOption, Option.some.injEq] at hd
    subst hd
    exact defaultOf_denotes hno hctors hdo

/-- Every value a new object holds denotes a value under `F`. It assumes that `noObject` denotes a
value under `F` (`NoObjectDenotes F`) and that so does every nullary constructor of a datatype of
`prog` without type arguments (`NullaryCtorsDenote prog F`). -/
theorem newObject_all (hno : NoObjectDenotes F) (hctors : NullaryCtorsDenote prog F)
    (c : TypeName) : (newObject prog c).All fun e => ∃ v, InterpLang.Denotes (P := CortexExpression) F e v :=
  ⟨fun r e he => initialFields_denotes hno hctors _ r e he, fun es hes => by
    simp [newObject, objOfFields] at hes⟩

/-- Every value a new array holds, its fields and its elements, denotes a value under `F`. It
assumes that `noObject` denotes a value under `F` (`NoObjectDenotes F`) and that so does every
nullary constructor of a datatype of `prog` without type arguments (`NullaryCtorsDenote prog F`). -/
theorem newArrayObject_all (hno : NoObjectDenotes F) (hctors : NullaryCtorsDenote prog F)
    {t : LMonoTy} {n : Nat} {o : Obj} (h : newArrayObject prog t n = .ok o) :
    o.All fun e => ∃ v, InterpLang.Denotes (P := CortexExpression) F e v := by
  simp only [newArrayObject, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i d hd
    simp only [Except.ok.injEq] at h
    subst h
    refine ⟨fun r e he => initialFields_denotes hno hctors _ r e he, fun es hes e he => ?_⟩
    simp only [Option.some.injEq] at hes
    subst hes
    rw [(Array.mem_replicate.1 he).2]
    exact elemDefault_denotes hno hctors hd

end -- public section

end Cortex
