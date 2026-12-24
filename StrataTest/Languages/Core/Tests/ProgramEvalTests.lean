/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Pipeline.Messages

meta import Strata.Languages.Core.Verifier
meta import Strata.Languages.Core.ProcedureEval
meta import Strata.Languages.Core.StatementEval
meta import Strata.Languages.Core.ProgramEvalM
import StrataDDM.Integration.Lean.HashCommands

meta section

namespace Core
private abbrev testLoc : ExprSourceLoc := ExprSourceLoc.synthesized "test"

---------------------------------------------------------------------

section Tests
open Std (ToFormat Format format)
open Procedure Statement Lambda.LTy.Syntax Lambda.LExpr.SyntaxMono Core.Syntax

/-- info: Error:
none
Expression Env:
State:


Evaluation Config:
Eval Depth: 200
Factory Functions:
func Int.Add :  ((x : int) (y : int)) → int;
func Int.Sub :  ((x : int) (y : int)) → int;
func Int.Mul :  ((x : int) (y : int)) → int;
func Int.Div :  ((x : int) (y : int)) → int;
func Int.SafeDiv :  ((x : int) (y : int)) → int
  requires !(y == 0);
func Int.Mod :  ((x : int) (y : int)) → int;
func Int.SafeMod :  ((x : int) (y : int)) → int
  requires !(y == 0);
func Int.DivT :  ((x : int) (y : int)) → int;
func Int.SafeDivT :  ((x : int) (y : int)) → int
  requires !(y == 0);
func Int.ModT :  ((x : int) (y : int)) → int;
func Int.SafeModT :  ((x : int) (y : int)) → int
  requires !(y == 0);
func Int.Neg :  ((x : int)) → int;
func Int.Lt :  ((x : int) (y : int)) → bool;
func Int.Le :  ((x : int) (y : int)) → bool;
func Int.Gt :  ((x : int) (y : int)) → bool;
func Int.Ge :  ((x : int) (y : int)) → bool;
func Real.Add :  ((x : real) (y : real)) → real;
func Real.Sub :  ((x : real) (y : real)) → real;
func Real.Mul :  ((x : real) (y : real)) → real;
func Real.Div :  ((x : real) (y : real)) → real;
func Real.Neg :  ((x : real)) → real;
func Real.Lt :  ((x : real) (y : real)) → bool;
func Real.Le :  ((x : real) (y : real)) → bool;
func Real.Gt :  ((x : real) (y : real)) → bool;
func Real.Ge :  ((x : real) (y : real)) → bool;
@[shortCircuit]
func Bool.And :  ((x : bool) (y : bool)) → bool;
@[shortCircuit]
func Bool.Or :  ((x : bool) (y : bool)) → bool;
@[shortCircuit]
func Bool.Implies :  ((x : bool) (y : bool)) → bool;
func Bool.Equiv :  ((x : bool) (y : bool)) → bool;
func Bool.Not :  ((x : bool)) → bool;
func Str.Length :  ((x : string)) → int;
func Str.Concat :  ((x : string) (y : string)) → string;
func Str.Substr :  ((x : string) (i : int) (n : int)) → string;
func Str.ToRegEx :  ((x : string)) → regex;
func Str.InRegEx :  ((x : string) (y : regex)) → bool;
func Str.PrefixOf :  ((x : string) (y : string)) → bool;
func Str.SuffixOf :  ((x : string) (y : string)) → bool;
func Str.Contains :  ((x : string) (y : string)) → bool;
func Str.IndexOf :  ((x : string) (y : string) (i : int)) → int;
func Str.Replace :  ((x : string) (y : string) (z : string)) → string;
func Str.At :  ((x : string) (y : int)) → string;
func Str.Lt :  ((x : string) (y : string)) → bool;
func Str.Le :  ((x : string) (y : string)) → bool;
func Str.ToCode :  ((x : string)) → int;
func Str.FromCode :  ((x : int)) → string;
func Str.FromInt :  ((x : int)) → string;
func Str.ToInt :  ((x : string)) → int;
func Re.All :  () → regex;
func Re.AllChar :  () → regex;
func Re.Range :  ((x : string) (y : string)) → regex;
func Re.Concat :  ((x : regex) (y : regex)) → regex;
func Re.Star :  ((x : regex)) → regex;
func Re.Plus :  ((x : regex)) → regex;
func Re.Loop :  ((x : regex) (n1 : int) (n2 : int)) → regex;
func Re.Union :  ((x : regex) (y : regex)) → regex;
func Re.Inter :  ((x : regex) (y : regex)) → regex;
func Re.Comp :  ((x : regex)) → regex;
func Re.None :  () → regex;
func mapConst : ∀[k, v]. ((d : v)) → (Map k v);
@[smtArrayOp select]
func select : ∀[k, v]. ((m : (Map k v)) (i : k)) → v;
@[smtArrayOp store]
func update : ∀[k, v]. ((m : (Map k v)) (i : k) (x : v)) → (Map k v);
func Map.split : ∀[k, v]. ((h : (Map k v)) (h1 : (Map k v)) (h2 : (Map k v)) (d : v)) → bool;
func Map.sepConj : ∀[k,
 v]. ((h : (Map k v)) (P1 : (arrow (Map k v) bool)) (P2 : (arrow (Map k v) bool)) (d : v)) → bool;
func Map.sepImp : ∀[k, v]. ((h : (Map k v)) (P1 : (arrow (Map k v) bool)) (P2 : (arrow (Map k v) bool)) (d : v)) → bool;
func Set.empty : ∀[a]. () → (Set a);
@[smtArrayOp select]
func Set.contains : ∀[a]. ((s : (Set a)) (x : a)) → bool;
func Set#diff : ∀[a]. ((s : (Set a)) (t : (Set a))) → a;
@[smtArrayOp store true]
func Set.insert : ∀[a]. ((s : (Set a)) (x : a)) → (Set a);
@[smtArrayOp store false]
func Set.remove : ∀[a]. ((s : (Set a)) (x : a)) → (Set a);
func Set.union : ∀[a]. ((s : (Set a)) (t : (Set a))) → (Set a);
func Set.intersect : ∀[a]. ((s : (Set a)) (t : (Set a))) → (Set a);
func Set.difference : ∀[a]. ((s : (Set a)) (t : (Set a))) → (Set a);
func Sequence.length : ∀[a]. ((s : (Sequence a))) → int;
func Sequence.empty : ∀[a]. () → (Sequence a);
func Sequence.append : ∀[a]. ((s1 : (Sequence a)) (s2 : (Sequence a))) → (Sequence a);
func Sequence.select : ∀[a]. ((s : (Sequence a)) (i : int)) → a
  requires int.le(0, i) && int.lt(i, Sequence.length(s));
func Sequence.select! : ∀[a]. ((s : (Sequence a)) (i : int)) → a;
func Sequence.build : ∀[a]. ((s : (Sequence a)) (v : a)) → (Sequence a);
func Sequence.update : ∀[a]. ((s : (Sequence a)) (i : int) (v : a)) → (Sequence a)
  requires int.le(0, i) && int.lt(i, Sequence.length(s));
func Sequence.update! : ∀[a]. ((s : (Sequence a)) (i : int) (v : a)) → (Sequence a);
func Sequence.contains : ∀[a]. ((s : (Sequence a)) (v : a)) → bool;
func Sequence.take : ∀[a]. ((s : (Sequence a)) (n : int)) → (Sequence a)
  requires int.le(0, n) && int.le(n, Sequence.length(s));
func Sequence.take! : ∀[a]. ((s : (Sequence a)) (n : int)) → (Sequence a);
func Sequence.drop : ∀[a]. ((s : (Sequence a)) (n : int)) → (Sequence a)
  requires int.le(0, n) && int.le(n, Sequence.length(s));
func Sequence.drop! : ∀[a]. ((s : (Sequence a)) (n : int)) → (Sequence a);
func Triggers.empty :  () → Triggers;
func Triggers.addGroup :  ((g : TriggerGroup) (t : Triggers)) → Triggers;
func TriggerGroup.empty :  () → TriggerGroup;
func TriggerGroup.addTrigger : ∀[a]. ((x : a) (t : TriggerGroup)) → TriggerGroup;
func Bv8.Concat :  ((x : bv8) (y : bv8)) → bv16;
func Bv16.Concat :  ((x : bv16) (y : bv16)) → bv32;
func Bv32.Concat :  ((x : bv32) (y : bv32)) → bv64;
func Bv1.ToUInt :  ((x : bv1)) → int;
func Bv8.ToUInt :  ((x : bv8)) → int;
func Bv16.ToUInt :  ((x : bv16)) → int;
func Bv32.ToUInt :  ((x : bv32)) → int;
func Bv64.ToUInt :  ((x : bv64)) → int;
func Bv128.ToUInt :  ((x : bv128)) → int;
func Bv1.ToInt :  ((x : bv1)) → int;
func Bv8.ToInt :  ((x : bv8)) → int;
func Bv16.ToInt :  ((x : bv16)) → int;
func Bv32.ToInt :  ((x : bv32)) → int;
func Bv64.ToInt :  ((x : bv64)) → int;
func Bv128.ToInt :  ((x : bv128)) → int;
func Int.ToBv1 :  ((x : int)) → bv1;
func Int.ToBv8 :  ((x : int)) → bv8;
func Int.ToBv16 :  ((x : int)) → bv16;
func Int.ToBv32 :  ((x : int)) → bv32;
func Int.ToBv64 :  ((x : int)) → bv64;
func Int.ToBv128 :  ((x : int)) → bv128;
func Bv8.Extract_7_7 :  ((x : bv8)) → bv1;
func Bv16.Extract_15_15 :  ((x : bv16)) → bv1;
func Bv16.Extract_7_0 :  ((x : bv16)) → bv8;
func Bv32.Extract_31_31 :  ((x : bv32)) → bv1;
func Bv32.Extract_15_0 :  ((x : bv32)) → bv16;
func Bv32.Extract_7_0 :  ((x : bv32)) → bv8;
func Bv64.Extract_31_0 :  ((x : bv64)) → bv32;
func Bv64.Extract_15_0 :  ((x : bv64)) → bv16;
func Bv64.Extract_7_0 :  ((x : bv64)) → bv8;
func Bv1.Neg :  ((x : bv1)) → bv1;
func Bv1.Add :  ((x : bv1) (y : bv1)) → bv1;
func Bv1.Sub :  ((x : bv1) (y : bv1)) → bv1;
func Bv1.Mul :  ((x : bv1) (y : bv1)) → bv1;
func Bv1.UDiv :  ((x : bv1) (y : bv1)) → bv1;
func Bv1.UMod :  ((x : bv1) (y : bv1)) → bv1;
func Bv1.SDiv :  ((x : bv1) (y : bv1)) → bv1;
func Bv1.SMod :  ((x : bv1) (y : bv1)) → bv1;
func Bv1.Not :  ((x : bv1)) → bv1;
func Bv1.And :  ((x : bv1) (y : bv1)) → bv1;
func Bv1.Or :  ((x : bv1) (y : bv1)) → bv1;
func Bv1.Xor :  ((x : bv1) (y : bv1)) → bv1;
func Bv1.Shl :  ((x : bv1) (y : bv1)) → bv1;
func Bv1.UShr :  ((x : bv1) (y : bv1)) → bv1;
func Bv1.SShr :  ((x : bv1) (y : bv1)) → bv1;
func Bv1.ULt :  ((x : bv1) (y : bv1)) → bool;
func Bv1.ULe :  ((x : bv1) (y : bv1)) → bool;
func Bv1.UGt :  ((x : bv1) (y : bv1)) → bool;
func Bv1.UGe :  ((x : bv1) (y : bv1)) → bool;
func Bv1.SLt :  ((x : bv1) (y : bv1)) → bool;
func Bv1.SLe :  ((x : bv1) (y : bv1)) → bool;
func Bv1.SGt :  ((x : bv1) (y : bv1)) → bool;
func Bv1.SGe :  ((x : bv1) (y : bv1)) → bool;
func Bv1.SNegOverflow :  ((x : bv1)) → bool;
func Bv1.SAddOverflow :  ((x : bv1) (y : bv1)) → bool;
func Bv1.SSubOverflow :  ((x : bv1) (y : bv1)) → bool;
func Bv1.SMulOverflow :  ((x : bv1) (y : bv1)) → bool;
func Bv1.SDivOverflow :  ((x : bv1) (y : bv1)) → bool;
func Bv1.UNegOverflow :  ((x : bv1)) → bool;
func Bv1.UAddOverflow :  ((x : bv1) (y : bv1)) → bool;
func Bv1.USubOverflow :  ((x : bv1) (y : bv1)) → bool;
func Bv1.UMulOverflow :  ((x : bv1) (y : bv1)) → bool;
func Bv8.Neg :  ((x : bv8)) → bv8;
func Bv8.Add :  ((x : bv8) (y : bv8)) → bv8;
func Bv8.Sub :  ((x : bv8) (y : bv8)) → bv8;
func Bv8.Mul :  ((x : bv8) (y : bv8)) → bv8;
func Bv8.UDiv :  ((x : bv8) (y : bv8)) → bv8;
func Bv8.UMod :  ((x : bv8) (y : bv8)) → bv8;
func Bv8.SDiv :  ((x : bv8) (y : bv8)) → bv8;
func Bv8.SMod :  ((x : bv8) (y : bv8)) → bv8;
func Bv8.Not :  ((x : bv8)) → bv8;
func Bv8.And :  ((x : bv8) (y : bv8)) → bv8;
func Bv8.Or :  ((x : bv8) (y : bv8)) → bv8;
func Bv8.Xor :  ((x : bv8) (y : bv8)) → bv8;
func Bv8.Shl :  ((x : bv8) (y : bv8)) → bv8;
func Bv8.UShr :  ((x : bv8) (y : bv8)) → bv8;
func Bv8.SShr :  ((x : bv8) (y : bv8)) → bv8;
func Bv8.ULt :  ((x : bv8) (y : bv8)) → bool;
func Bv8.ULe :  ((x : bv8) (y : bv8)) → bool;
func Bv8.UGt :  ((x : bv8) (y : bv8)) → bool;
func Bv8.UGe :  ((x : bv8) (y : bv8)) → bool;
func Bv8.SLt :  ((x : bv8) (y : bv8)) → bool;
func Bv8.SLe :  ((x : bv8) (y : bv8)) → bool;
func Bv8.SGt :  ((x : bv8) (y : bv8)) → bool;
func Bv8.SGe :  ((x : bv8) (y : bv8)) → bool;
func Bv8.SNegOverflow :  ((x : bv8)) → bool;
func Bv8.SAddOverflow :  ((x : bv8) (y : bv8)) → bool;
func Bv8.SSubOverflow :  ((x : bv8) (y : bv8)) → bool;
func Bv8.SMulOverflow :  ((x : bv8) (y : bv8)) → bool;
func Bv8.SDivOverflow :  ((x : bv8) (y : bv8)) → bool;
func Bv8.UNegOverflow :  ((x : bv8)) → bool;
func Bv8.UAddOverflow :  ((x : bv8) (y : bv8)) → bool;
func Bv8.USubOverflow :  ((x : bv8) (y : bv8)) → bool;
func Bv8.UMulOverflow :  ((x : bv8) (y : bv8)) → bool;
func Bv16.Neg :  ((x : bv16)) → bv16;
func Bv16.Add :  ((x : bv16) (y : bv16)) → bv16;
func Bv16.Sub :  ((x : bv16) (y : bv16)) → bv16;
func Bv16.Mul :  ((x : bv16) (y : bv16)) → bv16;
func Bv16.UDiv :  ((x : bv16) (y : bv16)) → bv16;
func Bv16.UMod :  ((x : bv16) (y : bv16)) → bv16;
func Bv16.SDiv :  ((x : bv16) (y : bv16)) → bv16;
func Bv16.SMod :  ((x : bv16) (y : bv16)) → bv16;
func Bv16.Not :  ((x : bv16)) → bv16;
func Bv16.And :  ((x : bv16) (y : bv16)) → bv16;
func Bv16.Or :  ((x : bv16) (y : bv16)) → bv16;
func Bv16.Xor :  ((x : bv16) (y : bv16)) → bv16;
func Bv16.Shl :  ((x : bv16) (y : bv16)) → bv16;
func Bv16.UShr :  ((x : bv16) (y : bv16)) → bv16;
func Bv16.SShr :  ((x : bv16) (y : bv16)) → bv16;
func Bv16.ULt :  ((x : bv16) (y : bv16)) → bool;
func Bv16.ULe :  ((x : bv16) (y : bv16)) → bool;
func Bv16.UGt :  ((x : bv16) (y : bv16)) → bool;
func Bv16.UGe :  ((x : bv16) (y : bv16)) → bool;
func Bv16.SLt :  ((x : bv16) (y : bv16)) → bool;
func Bv16.SLe :  ((x : bv16) (y : bv16)) → bool;
func Bv16.SGt :  ((x : bv16) (y : bv16)) → bool;
func Bv16.SGe :  ((x : bv16) (y : bv16)) → bool;
func Bv16.SNegOverflow :  ((x : bv16)) → bool;
func Bv16.SAddOverflow :  ((x : bv16) (y : bv16)) → bool;
func Bv16.SSubOverflow :  ((x : bv16) (y : bv16)) → bool;
func Bv16.SMulOverflow :  ((x : bv16) (y : bv16)) → bool;
func Bv16.SDivOverflow :  ((x : bv16) (y : bv16)) → bool;
func Bv16.UNegOverflow :  ((x : bv16)) → bool;
func Bv16.UAddOverflow :  ((x : bv16) (y : bv16)) → bool;
func Bv16.USubOverflow :  ((x : bv16) (y : bv16)) → bool;
func Bv16.UMulOverflow :  ((x : bv16) (y : bv16)) → bool;
func Bv32.Neg :  ((x : bv32)) → bv32;
func Bv32.Add :  ((x : bv32) (y : bv32)) → bv32;
func Bv32.Sub :  ((x : bv32) (y : bv32)) → bv32;
func Bv32.Mul :  ((x : bv32) (y : bv32)) → bv32;
func Bv32.UDiv :  ((x : bv32) (y : bv32)) → bv32;
func Bv32.UMod :  ((x : bv32) (y : bv32)) → bv32;
func Bv32.SDiv :  ((x : bv32) (y : bv32)) → bv32;
func Bv32.SMod :  ((x : bv32) (y : bv32)) → bv32;
func Bv32.Not :  ((x : bv32)) → bv32;
func Bv32.And :  ((x : bv32) (y : bv32)) → bv32;
func Bv32.Or :  ((x : bv32) (y : bv32)) → bv32;
func Bv32.Xor :  ((x : bv32) (y : bv32)) → bv32;
func Bv32.Shl :  ((x : bv32) (y : bv32)) → bv32;
func Bv32.UShr :  ((x : bv32) (y : bv32)) → bv32;
func Bv32.SShr :  ((x : bv32) (y : bv32)) → bv32;
func Bv32.ULt :  ((x : bv32) (y : bv32)) → bool;
func Bv32.ULe :  ((x : bv32) (y : bv32)) → bool;
func Bv32.UGt :  ((x : bv32) (y : bv32)) → bool;
func Bv32.UGe :  ((x : bv32) (y : bv32)) → bool;
func Bv32.SLt :  ((x : bv32) (y : bv32)) → bool;
func Bv32.SLe :  ((x : bv32) (y : bv32)) → bool;
func Bv32.SGt :  ((x : bv32) (y : bv32)) → bool;
func Bv32.SGe :  ((x : bv32) (y : bv32)) → bool;
func Bv32.SNegOverflow :  ((x : bv32)) → bool;
func Bv32.SAddOverflow :  ((x : bv32) (y : bv32)) → bool;
func Bv32.SSubOverflow :  ((x : bv32) (y : bv32)) → bool;
func Bv32.SMulOverflow :  ((x : bv32) (y : bv32)) → bool;
func Bv32.SDivOverflow :  ((x : bv32) (y : bv32)) → bool;
func Bv32.UNegOverflow :  ((x : bv32)) → bool;
func Bv32.UAddOverflow :  ((x : bv32) (y : bv32)) → bool;
func Bv32.USubOverflow :  ((x : bv32) (y : bv32)) → bool;
func Bv32.UMulOverflow :  ((x : bv32) (y : bv32)) → bool;
func Bv64.Neg :  ((x : bv64)) → bv64;
func Bv64.Add :  ((x : bv64) (y : bv64)) → bv64;
func Bv64.Sub :  ((x : bv64) (y : bv64)) → bv64;
func Bv64.Mul :  ((x : bv64) (y : bv64)) → bv64;
func Bv64.UDiv :  ((x : bv64) (y : bv64)) → bv64;
func Bv64.UMod :  ((x : bv64) (y : bv64)) → bv64;
func Bv64.SDiv :  ((x : bv64) (y : bv64)) → bv64;
func Bv64.SMod :  ((x : bv64) (y : bv64)) → bv64;
func Bv64.Not :  ((x : bv64)) → bv64;
func Bv64.And :  ((x : bv64) (y : bv64)) → bv64;
func Bv64.Or :  ((x : bv64) (y : bv64)) → bv64;
func Bv64.Xor :  ((x : bv64) (y : bv64)) → bv64;
func Bv64.Shl :  ((x : bv64) (y : bv64)) → bv64;
func Bv64.UShr :  ((x : bv64) (y : bv64)) → bv64;
func Bv64.SShr :  ((x : bv64) (y : bv64)) → bv64;
func Bv64.ULt :  ((x : bv64) (y : bv64)) → bool;
func Bv64.ULe :  ((x : bv64) (y : bv64)) → bool;
func Bv64.UGt :  ((x : bv64) (y : bv64)) → bool;
func Bv64.UGe :  ((x : bv64) (y : bv64)) → bool;
func Bv64.SLt :  ((x : bv64) (y : bv64)) → bool;
func Bv64.SLe :  ((x : bv64) (y : bv64)) → bool;
func Bv64.SGt :  ((x : bv64) (y : bv64)) → bool;
func Bv64.SGe :  ((x : bv64) (y : bv64)) → bool;
func Bv64.SNegOverflow :  ((x : bv64)) → bool;
func Bv64.SAddOverflow :  ((x : bv64) (y : bv64)) → bool;
func Bv64.SSubOverflow :  ((x : bv64) (y : bv64)) → bool;
func Bv64.SMulOverflow :  ((x : bv64) (y : bv64)) → bool;
func Bv64.SDivOverflow :  ((x : bv64) (y : bv64)) → bool;
func Bv64.UNegOverflow :  ((x : bv64)) → bool;
func Bv64.UAddOverflow :  ((x : bv64) (y : bv64)) → bool;
func Bv64.USubOverflow :  ((x : bv64) (y : bv64)) → bool;
func Bv64.UMulOverflow :  ((x : bv64) (y : bv64)) → bool;
func Bv128.Neg :  ((x : bv128)) → bv128;
func Bv128.Add :  ((x : bv128) (y : bv128)) → bv128;
func Bv128.Sub :  ((x : bv128) (y : bv128)) → bv128;
func Bv128.Mul :  ((x : bv128) (y : bv128)) → bv128;
func Bv128.UDiv :  ((x : bv128) (y : bv128)) → bv128;
func Bv128.UMod :  ((x : bv128) (y : bv128)) → bv128;
func Bv128.SDiv :  ((x : bv128) (y : bv128)) → bv128;
func Bv128.SMod :  ((x : bv128) (y : bv128)) → bv128;
func Bv128.Not :  ((x : bv128)) → bv128;
func Bv128.And :  ((x : bv128) (y : bv128)) → bv128;
func Bv128.Or :  ((x : bv128) (y : bv128)) → bv128;
func Bv128.Xor :  ((x : bv128) (y : bv128)) → bv128;
func Bv128.Shl :  ((x : bv128) (y : bv128)) → bv128;
func Bv128.UShr :  ((x : bv128) (y : bv128)) → bv128;
func Bv128.SShr :  ((x : bv128) (y : bv128)) → bv128;
func Bv128.ULt :  ((x : bv128) (y : bv128)) → bool;
func Bv128.ULe :  ((x : bv128) (y : bv128)) → bool;
func Bv128.UGt :  ((x : bv128) (y : bv128)) → bool;
func Bv128.UGe :  ((x : bv128) (y : bv128)) → bool;
func Bv128.SLt :  ((x : bv128) (y : bv128)) → bool;
func Bv128.SLe :  ((x : bv128) (y : bv128)) → bool;
func Bv128.SGt :  ((x : bv128) (y : bv128)) → bool;
func Bv128.SGe :  ((x : bv128) (y : bv128)) → bool;
func Bv128.SNegOverflow :  ((x : bv128)) → bool;
func Bv128.SAddOverflow :  ((x : bv128) (y : bv128)) → bool;
func Bv128.SSubOverflow :  ((x : bv128) (y : bv128)) → bool;
func Bv128.SMulOverflow :  ((x : bv128) (y : bv128)) → bool;
func Bv128.SDivOverflow :  ((x : bv128) (y : bv128)) → bool;
func Bv128.UNegOverflow :  ((x : bv128)) → bool;
func Bv128.UAddOverflow :  ((x : bv128) (y : bv128)) → bool;
func Bv128.USubOverflow :  ((x : bv128) (y : bv128)) → bool;
func Bv128.UMulOverflow :  ((x : bv128) (y : bv128)) → bool;
func Bv1.SafeAdd :  ((x : bv1) (y : bv1)) → bv1
  requires !(bv1.sAddOverflow(x, y));
func Bv1.SafeSub :  ((x : bv1) (y : bv1)) → bv1
  requires !(bv1.sSubOverflow(x, y));
func Bv1.SafeMul :  ((x : bv1) (y : bv1)) → bv1
  requires !(bv1.sMulOverflow(x, y));
func Bv1.SafeNeg :  ((x : bv1)) → bv1
  requires !(bv1.sNegOverflow(x));
func Bv1.SafeUAdd :  ((x : bv1) (y : bv1)) → bv1
  requires !(bv1.uAddOverflow(x, y));
func Bv1.SafeUSub :  ((x : bv1) (y : bv1)) → bv1
  requires !(bv1.uSubOverflow(x, y));
func Bv1.SafeUMul :  ((x : bv1) (y : bv1)) → bv1
  requires !(bv1.uMulOverflow(x, y));
func Bv1.SafeUNeg :  ((x : bv1)) → bv1
  requires !(bv1.uNegOverflow(x));
func Bv8.SafeAdd :  ((x : bv8) (y : bv8)) → bv8
  requires !(bv8.sAddOverflow(x, y));
func Bv8.SafeSub :  ((x : bv8) (y : bv8)) → bv8
  requires !(bv8.sSubOverflow(x, y));
func Bv8.SafeMul :  ((x : bv8) (y : bv8)) → bv8
  requires !(bv8.sMulOverflow(x, y));
func Bv8.SafeNeg :  ((x : bv8)) → bv8
  requires !(bv8.sNegOverflow(x));
func Bv8.SafeUAdd :  ((x : bv8) (y : bv8)) → bv8
  requires !(bv8.uAddOverflow(x, y));
func Bv8.SafeUSub :  ((x : bv8) (y : bv8)) → bv8
  requires !(bv8.uSubOverflow(x, y));
func Bv8.SafeUMul :  ((x : bv8) (y : bv8)) → bv8
  requires !(bv8.uMulOverflow(x, y));
func Bv8.SafeUNeg :  ((x : bv8)) → bv8
  requires !(bv8.uNegOverflow(x));
func Bv16.SafeAdd :  ((x : bv16) (y : bv16)) → bv16
  requires !(bv16.sAddOverflow(x, y));
func Bv16.SafeSub :  ((x : bv16) (y : bv16)) → bv16
  requires !(bv16.sSubOverflow(x, y));
func Bv16.SafeMul :  ((x : bv16) (y : bv16)) → bv16
  requires !(bv16.sMulOverflow(x, y));
func Bv16.SafeNeg :  ((x : bv16)) → bv16
  requires !(bv16.sNegOverflow(x));
func Bv16.SafeUAdd :  ((x : bv16) (y : bv16)) → bv16
  requires !(bv16.uAddOverflow(x, y));
func Bv16.SafeUSub :  ((x : bv16) (y : bv16)) → bv16
  requires !(bv16.uSubOverflow(x, y));
func Bv16.SafeUMul :  ((x : bv16) (y : bv16)) → bv16
  requires !(bv16.uMulOverflow(x, y));
func Bv16.SafeUNeg :  ((x : bv16)) → bv16
  requires !(bv16.uNegOverflow(x));
func Bv32.SafeAdd :  ((x : bv32) (y : bv32)) → bv32
  requires !(bv32.sAddOverflow(x, y));
func Bv32.SafeSub :  ((x : bv32) (y : bv32)) → bv32
  requires !(bv32.sSubOverflow(x, y));
func Bv32.SafeMul :  ((x : bv32) (y : bv32)) → bv32
  requires !(bv32.sMulOverflow(x, y));
func Bv32.SafeNeg :  ((x : bv32)) → bv32
  requires !(bv32.sNegOverflow(x));
func Bv32.SafeUAdd :  ((x : bv32) (y : bv32)) → bv32
  requires !(bv32.uAddOverflow(x, y));
func Bv32.SafeUSub :  ((x : bv32) (y : bv32)) → bv32
  requires !(bv32.uSubOverflow(x, y));
func Bv32.SafeUMul :  ((x : bv32) (y : bv32)) → bv32
  requires !(bv32.uMulOverflow(x, y));
func Bv32.SafeUNeg :  ((x : bv32)) → bv32
  requires !(bv32.uNegOverflow(x));
func Bv64.SafeAdd :  ((x : bv64) (y : bv64)) → bv64
  requires !(bv64.sAddOverflow(x, y));
func Bv64.SafeSub :  ((x : bv64) (y : bv64)) → bv64
  requires !(bv64.sSubOverflow(x, y));
func Bv64.SafeMul :  ((x : bv64) (y : bv64)) → bv64
  requires !(bv64.sMulOverflow(x, y));
func Bv64.SafeNeg :  ((x : bv64)) → bv64
  requires !(bv64.sNegOverflow(x));
func Bv64.SafeUAdd :  ((x : bv64) (y : bv64)) → bv64
  requires !(bv64.uAddOverflow(x, y));
func Bv64.SafeUSub :  ((x : bv64) (y : bv64)) → bv64
  requires !(bv64.uSubOverflow(x, y));
func Bv64.SafeUMul :  ((x : bv64) (y : bv64)) → bv64
  requires !(bv64.uMulOverflow(x, y));
func Bv64.SafeUNeg :  ((x : bv64)) → bv64
  requires !(bv64.uNegOverflow(x));
func Bv128.SafeAdd :  ((x : bv128) (y : bv128)) → bv128
  requires !(bv128.sAddOverflow(x, y));
func Bv128.SafeSub :  ((x : bv128) (y : bv128)) → bv128
  requires !(bv128.sSubOverflow(x, y));
func Bv128.SafeMul :  ((x : bv128) (y : bv128)) → bv128
  requires !(bv128.sMulOverflow(x, y));
func Bv128.SafeNeg :  ((x : bv128)) → bv128
  requires !(bv128.sNegOverflow(x));
func Bv128.SafeUAdd :  ((x : bv128) (y : bv128)) → bv128
  requires !(bv128.uAddOverflow(x, y));
func Bv128.SafeUSub :  ((x : bv128) (y : bv128)) → bv128
  requires !(bv128.uSubOverflow(x, y));
func Bv128.SafeUMul :  ((x : bv128) (y : bv128)) → bv128
  requires !(bv128.uMulOverflow(x, y));
func Bv128.SafeUNeg :  ((x : bv128)) → bv128
  requires !(bv128.uNegOverflow(x));
func Bv1.SafeSDiv :  ((x : bv1) (y : bv1)) → bv1
  requires !(y == bv{1}(0))
  requires !(bv1.sDivOverflow(x, y));
func Bv1.SafeSMod :  ((x : bv1) (y : bv1)) → bv1
  requires !(y == bv{1}(0))
  requires !(bv1.sDivOverflow(x, y));
func Bv8.SafeSDiv :  ((x : bv8) (y : bv8)) → bv8
  requires !(y == bv{8}(0))
  requires !(bv8.sDivOverflow(x, y));
func Bv8.SafeSMod :  ((x : bv8) (y : bv8)) → bv8
  requires !(y == bv{8}(0))
  requires !(bv8.sDivOverflow(x, y));
func Bv16.SafeSDiv :  ((x : bv16) (y : bv16)) → bv16
  requires !(y == bv{16}(0))
  requires !(bv16.sDivOverflow(x, y));
func Bv16.SafeSMod :  ((x : bv16) (y : bv16)) → bv16
  requires !(y == bv{16}(0))
  requires !(bv16.sDivOverflow(x, y));
func Bv32.SafeSDiv :  ((x : bv32) (y : bv32)) → bv32
  requires !(y == bv{32}(0))
  requires !(bv32.sDivOverflow(x, y));
func Bv32.SafeSMod :  ((x : bv32) (y : bv32)) → bv32
  requires !(y == bv{32}(0))
  requires !(bv32.sDivOverflow(x, y));
func Bv64.SafeSDiv :  ((x : bv64) (y : bv64)) → bv64
  requires !(y == bv{64}(0))
  requires !(bv64.sDivOverflow(x, y));
func Bv64.SafeSMod :  ((x : bv64) (y : bv64)) → bv64
  requires !(y == bv{64}(0))
  requires !(bv64.sDivOverflow(x, y));
func Bv128.SafeSDiv :  ((x : bv128) (y : bv128)) → bv128
  requires !(y == bv{128}(0))
  requires !(bv128.sDivOverflow(x, y));
func Bv128.SafeSMod :  ((x : bv128) (y : bv128)) → bv128
  requires !(y == bv{128}(0))
  requires !(bv128.sDivOverflow(x, y));
func CpStr.Length :  ((x : cpString)) → int;
func CpStr.Concat :  ((x : cpString) (y : cpString)) → cpString;
func CpStr.Substr :  ((x : cpString) (i : int) (n : int)) → cpString;
func CpStr.At :  ((x : cpString) (y : int)) → cpString;
func CpStr.IndexOf :  ((x : cpString) (y : cpString) (i : int)) → int;
func CpStr.Contains :  ((x : cpString) (y : cpString)) → bool;
func CpStr.PrefixOf :  ((x : cpString) (y : cpString)) → bool;
func CpStr.SuffixOf :  ((x : cpString) (y : cpString)) → bool;
func CpStr.Replace :  ((x : cpString) (y : cpString) (z : cpString)) → cpString;
func CpStr.Lt :  ((x : cpString) (y : cpString)) → bool;
func CpStr.Le :  ((x : cpString) (y : cpString)) → bool;
func CpStr.ToCode :  ((x : cpString)) → int;
func CpStr.FromCode :  ((x : int)) → cpString;
func CpStr.ToInt :  ((x : cpString)) → int;
func CpStr.FromInt :  ((x : int)) → cpString;
func U16Str.Length :  ((x : u16String)) → int;
func U16Str.Concat :  ((x : u16String) (y : u16String)) → u16String;
func U16Str.Substr :  ((x : u16String) (i : int) (n : int)) → u16String;
func U16Str.At :  ((x : u16String) (y : int)) → u16String;
func U16Str.IndexOf :  ((x : u16String) (y : u16String) (i : int)) → int;
func U16Str.Contains :  ((x : u16String) (y : u16String)) → bool;
func U16Str.PrefixOf :  ((x : u16String) (y : u16String)) → bool;
func U16Str.SuffixOf :  ((x : u16String) (y : u16String)) → bool;
func U16Str.Replace :  ((x : u16String) (y : u16String) (z : u16String)) → u16String;
func U16Str.Lt :  ((x : u16String) (y : u16String)) → bool;
func U16Str.Le :  ((x : u16String) (y : u16String)) → bool;
func U16Str.ToCode :  ((x : u16String)) → int;
func U16Str.FromCode :  ((x : int)) → u16String;
func U16Str.ToInt :  ((x : u16String)) → int;
func U16Str.FromInt :  ((x : int)) → u16String;
func U8Str.Length :  ((x : u8String)) → int;
func U8Str.Concat :  ((x : u8String) (y : u8String)) → u8String;
func U8Str.Substr :  ((x : u8String) (i : int) (n : int)) → u8String;
func U8Str.At :  ((x : u8String) (y : int)) → u8String;
func U8Str.IndexOf :  ((x : u8String) (y : u8String) (i : int)) → int;
func U8Str.Contains :  ((x : u8String) (y : u8String)) → bool;
func U8Str.PrefixOf :  ((x : u8String) (y : u8String)) → bool;
func U8Str.SuffixOf :  ((x : u8String) (y : u8String)) → bool;
func U8Str.Replace :  ((x : u8String) (y : u8String) (z : u8String)) → u8String;
func U8Str.Lt :  ((x : u8String) (y : u8String)) → bool;
func U8Str.Le :  ((x : u8String) (y : u8String)) → bool;
func U8Str.ToCode :  ((x : u8String)) → int;
func U8Str.FromCode :  ((x : int)) → u8String;
func U8Str.ToInt :  ((x : u8String)) → int;
func U8Str.FromInt :  ((x : int)) → u8String;
func U32Str.Length :  ((x : u32String)) → int;
func U32Str.Concat :  ((x : u32String) (y : u32String)) → u32String;
func U32Str.Substr :  ((x : u32String) (i : int) (n : int)) → u32String;
func U32Str.At :  ((x : u32String) (y : int)) → u32String;
func U32Str.IndexOf :  ((x : u32String) (y : u32String) (i : int)) → int;
func U32Str.Contains :  ((x : u32String) (y : u32String)) → bool;
func U32Str.PrefixOf :  ((x : u32String) (y : u32String)) → bool;
func U32Str.SuffixOf :  ((x : u32String) (y : u32String)) → bool;
func U32Str.Replace :  ((x : u32String) (y : u32String) (z : u32String)) → u32String;
func U32Str.Lt :  ((x : u32String) (y : u32String)) → bool;
func U32Str.Le :  ((x : u32String) (y : u32String)) → bool;
func U32Str.ToCode :  ((x : u32String)) → int;
func U32Str.FromCode :  ((x : int)) → u32String;
func U32Str.ToInt :  ((x : u32String)) → int;
func U32Str.FromInt :  ((x : int)) → u32String;
func Str.Scalar :  ((x : string)) → bool;
func CpStr.Scalar :  ((x : cpString)) → bool;
func U32Str.Scalar :  ((x : u32String)) → bool;
func CpStr.InSmt :  ((x : cpString)) → bool;
func U32Str.InSmt :  ((x : u32String)) → bool;
func CpStr.EscOnly :  ((x : cpString)) → bool;
func Str.Ascii :  ((x : string)) → bool;
func CpStr.Ascii :  ((x : cpString)) → bool;
func U16Str.Ascii :  ((x : u16String)) → bool;
func U8Str.Ascii :  ((x : u8String)) → bool;
func U32Str.Ascii :  ((x : u32String)) → bool;
func Str.Latin1 :  ((x : string)) → bool;
func CpStr.Latin1 :  ((x : cpString)) → bool;
func U16Str.Latin1 :  ((x : u16String)) → bool;
func U32Str.Latin1 :  ((x : u32String)) → bool;
func Str.NoAstralHigh :  ((x : string)) → bool;
func CpStr.NoAstralHigh :  ((x : cpString)) → bool;
func U16Str.NoAstralHigh :  ((x : u16String)) → bool;
func Str.NoPairing :  ((x : string)) → bool;
func CpStr.NoPairing :  ((x : cpString)) → bool;
func U16Str.WfUtf16 :  ((x : u16String)) → bool;
func U8Str.WfUtf8 :  ((x : u8String)) → bool;
func U8Str.WfUtf8Pass :  ((x : u8String)) → bool;
func U32Str.FitsU16 :  ((x : u32String)) → bool;
func U32Str.FitsCp :  ((x : u32String)) → bool;
func Str.WidenCp :  ((x : string)) → cpString;
func U8Str.WidenU16 :  ((x : u8String)) → u16String;
func U16Str.WidenU32 :  ((x : u16String)) → u32String;
func CpStr.WidenU32 :  ((x : cpString)) → u32String;
func CpStr.CastSmt :  ((x : cpString)) → string
  requires cpstr.in_smt(x);
func U16Str.CastU8 :  ((x : u16String)) → u8String
  requires u16str.latin1(x);
func U32Str.CastU16 :  ((x : u32String)) → u16String
  requires u32str.fits_u16(x);
func U32Str.CastCp :  ((x : u32String)) → cpString
  requires u32str.fits_cp(x);
func CpStr.EncodeUtf16 :  ((x : cpString)) → u16String;
func U16Str.DecodeUtf16 :  ((x : u16String)) → cpString;
func CpStr.EncodeUtf8 :  ((x : cpString)) → u8String
  requires cpstr.scalar(x);
func CpStr.EncodeUtf8Pass :  ((x : cpString)) → u8String;
func CpStr.EncodeUtf8Esc :  ((x : cpString)) → u8String
  requires cpstr.esc_only(x);
func U8Str.DecodeUtf8 :  ((x : u8String)) → cpString
  requires u8str.wf_utf8(x);
func U8Str.DecodeUtf8Pass :  ((x : u8String)) → cpString
  requires u8str.wf_utf8_pass(x);
func U8Str.DecodeUtf8Esc :  ((x : u8String)) → cpString;


Datatypes:

Path Conditions:


Warnings:
[]
Deferred Proof Obligations:
Label: ret_y_lt_0
Property: assert
Assumptions:
(0_lt_x, int.lt(0, x@1))
Proof Obligation:
int.lt(int.neg(x@1), 0)
-/
#guard_msgs in
#eval do let E := Env.init
         let (E, _stats) := Core.Procedure.eval E
              { header := {name := "P",
                           typeArgs := [],
                           inputs := [("x", mty[int])],
                           outputs := [("y", mty[int])] },
                spec := {
                    preconditions := [("0_lt_x", ⟨eb[((~Int.Lt #0) x)], .Default, #[]⟩)],
                    postconditions := [("ret_y_lt_0", ⟨eb[((~Int.Lt y) #0)], .Default, #[]⟩)] },
                body := .structured [
                  Statement.set "y" eb[(~Int.Neg x)] .empty
                ] false
              }
          return format E


end Tests

---------------------------------------------------------------------

section ConcreteInterpretation

/-! ## Concrete Interpretation Tests
-/

open Strata Lambda.LTy.Syntax
open Std (ToFormat Format format)

private def parseAndTypeCheck (pgm : StrataDDM.Program) (typeCheck : Bool := true) :
    Except Message Core.Program := do
  let (cst, _errs) := TransM.run Inhabited.default (translateProgram pgm)
  if typeCheck then Core.typeCheck { VerifyOptions.default with verbose := .quiet } cst
  else pure cst

/-- `p` with the bodies of the procedures named in `names` marked opaque (`Body.isOpaque`). -/
private def markOpaque (names : List String) (p : Core.Program) : Core.Program :=
  { p with decls := p.decls.map fun
    | .proc q md =>
      if names.contains q.header.name.name then
        .proc { q with body := match q.body with
          | .structured ss _ => .structured ss true
          | b => b } md
      else .proc q md
    | d => d }

private def runProc (pgm : StrataDDM.Program) (procName : String)
    (args : List Expression.Expr := [])
    (fuel : Nat := 10000) (ignoreAssumes : Bool := false) (typeCheck : Bool := true)
    (mode : Imperative.CallMode := .execute) (opaqueProcs : List String := []) : IO Unit := do
  match parseAndTypeCheck pgm typeCheck with
  | .error e => IO.println s!"type error: {e.message}"
  | .ok prog =>
    let prog := markOpaque opaqueProcs prog
    match prog.run with
    | .ok E =>
      let proc := Core.Program.Procedure.find? prog ⟨procName, ()⟩
      match proc with
      | none => IO.println "procedure not found"
      | some p =>
        let lhs := p.header.outputs.keys
        let assumePolicy : AssumePolicy := if ignoreAssumes then .ignore else .enforce
        let opts : EvalOpts :=
          { fuel := E.exprEnv.config.fuel, assertPolicy := .halt, assumePolicy, callMode := mode }
        let r := Core.Program.callEval opts E procName lhs args fuel
        match r.halt with
        | none =>
          let outputs := r.outputs.map fun (name, val) =>
            s!"{name} = {val.map (fun v => toString (format v))}"
          IO.println (String.intercalate ", " outputs)
        | some h => IO.println s!"error: {h.describe}"
    | .error diag => IO.println s!"error: {diag}"

-- Simple assignment
private def simplePgm : StrataDDM.Program :=
#strata
program Core;
procedure Test(out y : int)
{
  y := 42;
};
#end

/-- info: y = (some 42) -/
#guard_msgs in
#eval runProc simplePgm "Test"

-- Arithmetic
private def arithPgm : StrataDDM.Program :=
#strata
program Core;
procedure Test(x : int, out y : int)
{
  y := int.add(x, x);
};
#end

/-- info: y = (some 10) -/
#guard_msgs in
#eval runProc arithPgm "Test" [.intConst testLoc 5]

-- If-then-else
private def itePgm : StrataDDM.Program :=
#strata
program Core;
procedure Test(x : int, out y : int)
{
  if (int.gt(x, 0)) {
    y := x;
  } else {
    y := int.sub(0, x);
  }
};
#end

/-- info: y = (some 7) -/
#guard_msgs in
#eval runProc itePgm "Test" [.intConst testLoc 7]

/-- info: y = (some 3) -/
#guard_msgs in
#eval runProc itePgm "Test" [.intConst testLoc (-3)]

-- Procedure call
private def callPgm : StrataDDM.Program :=
#strata
program Core;
procedure Double(n : int, out result : int)
{
  result := int.add(n, n);
};
procedure Test(x : int, out y : int)
{
  call Double(x, out y);
};
#end

/-- info: y = (some 20) -/
#guard_msgs in
#eval runProc callPgm "Test" [.intConst testLoc 10]

-- Chained procedure calls (DoubleTwice)
private def chainedCallPgm : StrataDDM.Program :=
#strata
program Core;
procedure Double(n : int, out result : int)
{
  result := int.add(n, n);
};
procedure Test(x : int, out output : int)
{
  call Double(x, out output);
  call Double(output, out output);
};
#end

/-- info: output = (some 20) -/
#guard_msgs in
#eval runProc chainedCallPgm "Test" [.intConst testLoc 5]

private def inoutCallPgm : StrataDDM.Program :=
#strata
program Core;
procedure Bump(inout n : int, k : int)
{
  n := int.add(n, k);
};
procedure Test(out n : int)
{
  n := 5;
  call Bump(inout n, 3);
};
#end

/-- info: n = (some 8) -/
#guard_msgs in
#eval runProc inoutCallPgm "Test"

-- Loop (sum of 0..n-1)
private def loopPgm : StrataDDM.Program :=
#strata
program Core;
procedure Test(n : int, out sum : int)
{
  var i : int;
  sum := 0;
  i := 0;
  while (int.le(i, n))
  {
    sum := int.add(sum, i);
    i := int.add(i, 1);
  }
};
#end

/-- info: sum = (some 15) -/
#guard_msgs in
#eval runProc loopPgm "Test" [.intConst testLoc 5]

-- Assertion success
private def assertSuccessPgm : StrataDDM.Program :=
#strata
program Core;
procedure Test(out y : int)
{
  y := 42;
  check [check]: (y == 42);
};
#end

/-- info: y = (some 42) -/
#guard_msgs in
#eval runProc assertSuccessPgm "Test"

-- Assertion failure
private def assertFailPgm : StrataDDM.Program :=
#strata
program Core;
procedure Test(out y : int)
{
  y := 42;
  check [check]: (y == 0);
};
#end

/-- info: error: assert (check) failed -/
#guard_msgs in
#eval runProc assertFailPgm "Test"

-- Nested blocks with scoping
private def blockPgm : StrataDDM.Program :=
#strata
program Core;
procedure Test(out y : int)
{
  y := 0;
  anon0: {
    var x : int;
    x := 10;
    y := x;
  }
};
#end

/-- info: y = (some 10) -/
#guard_msgs in
#eval runProc blockPgm "Test"

-- ### `moreFns` threading
--
-- Regression coverage for the `moreFns` parameter on `Program.run`. A
-- downstream language (e.g. StrataPython's `int_pow`, `int_rshift`) registers
-- factory functions carrying a `concreteEval`. Those functions must reach the
-- runtime evaluator, or every downstream assert referencing them stays
-- symbolic — the exact failure mode this CR was written to fix. A revert here
-- would surface as ~67 Python differential-test failures two packages away;
-- this test fails next to the code instead.

-- Minimal factory function with a `concreteEval` that doubles its Int arg.
private def dummyDouble : Lambda.LFunc CoreLParams :=
  { name := "dummy_double",
    typeArgs := [],
    inputs := [("x", mty[int])],
    output := mty[int],
    concreteEval := some (fun md _ args => match args with
      | [x] => (Lambda.LExpr.denoteInt x).map (fun v => Lambda.LExpr.intConst md (2 * v))
      | _ => none) }

-- Empty Core program — no decls, no procedures. All we're testing is that
-- `Program.run` threads `moreFns` into the runtime factory. Bypasses DDM
-- parsing (which requires every referenced name to be declared) and
-- procedure-call plumbing (which is exercised by every other test above).
private def emptyProg : Core.Program := { decls := [] }

-- Check that after `Program.run`, the runtime evaluator's factory contains
-- `dummy_double` and its `concreteEval` folds `x → 2 * x` on a concrete
-- argument. Without the `moreFns` plumbing on `Program.run` (i.e. before
-- this CR), the factory would not receive the entry and the same call
-- would stay as an unresolved `.op "dummy_double" …`.
private def moreFnsFolds (moreFns : Lambda.Factory CoreLParams) : IO Unit := do
  match emptyProg.run (moreFns := moreFns) with
  | .error diag => IO.println s!"error: {diag}"
  | .ok E =>
    let call : Core.CoreExpr :=
      Lambda.LExpr.mkApp testLoc (.op testLoc "dummy_double" (some mty[int]))
        [Lambda.LExpr.intConst testLoc 21]
    let result := (Lambda.LExpr.evalWithLState E.exprEnv.config.fuel E.exprEnv call).fst
    IO.println s!"result = {format result}"

-- With `moreFns` supplying a `concreteEval` for `dummy_double`, the call
-- folds to `2 * 21 = 42`.
/-- info: result = 42 -/
#guard_msgs in
#eval moreFnsFolds (.ofArray #[dummyDouble])

-- Sanity: without `moreFns`, the same call stays symbolic (no `concreteEval`
-- reachable). This pins that the fold in the previous test comes from the
-- `moreFns` plumbing, not a base-factory fallback.
/-- info: result = dummy_double(21) -/
#guard_msgs in
#eval moreFnsFolds Lambda.FactoryG.default

-- Collision: a `moreFns` entry that redefines a base-factory name makes
-- `Program.run` error instead of silently keeping one of the two entries.
-- `Int.Add` is a Core base-factory function, so this pins the checked
-- `addFactory` fold-in on the `Program.run` path: weakening it back to a
-- silent-skip append would turn this diagnostic into a successful run.
/--
info: error: A function of name Int.Add already exists! Redefinitions are not allowed.
Existing Function: func Int.Add :  ((x : int) (y : int)) → int;
New Function:func Int.Add :  ((x : int)) → int;
-/
#guard_msgs in
#eval moreFnsFolds (.ofArray #[{ dummyDouble with name := "Int.Add" }])

-- An abstract procedure runs its contract: its non-free preconditions are checked, and its free
-- preconditions and postconditions are assumed. With `x = 5` the non-free precondition holds and
-- the free one (`x > 10`) does not, so the run, which enforces assumptions here, stops at it.
private def abstractPgm : StrataDDM.Program :=
#strata
program Core;
procedure Abs(x : int)
spec {
  requires [pre]: int.gt(x, 0);
  free requires [freePre]: int.gt(x, 10);
  ensures [post]: int.gt(x, 0);
};
#end

/-- info: error: assumption (freePre) is false under replay environment -/
#guard_msgs in
#eval runProc abstractPgm "Abs" [.intConst testLoc 5]

-- With `x = 0` the precondition fails at the call.
/-- info: error: assert (pre) failed -/
#guard_msgs in
#eval runProc abstractPgm "Abs" [.intConst testLoc 0]

-- An abstract procedure whose postcondition reads its inout parameter: its contract gives the
-- parameter the default of its type, `0`, which does not satisfy the postcondition `X > old X`, so
-- the assumed postcondition stops the run.
private def abstractOutPgm : StrataDDM.Program :=
#strata
program Core;
procedure AbsOut(inout X : int)
spec {
  requires [pre]: int.gt(X, 0);
  ensures [post]: int.gt(X, old X);
};
#end

/-- info: error: assumption (post) is false under replay environment -/
#guard_msgs in
#eval runProc abstractOutPgm "AbsOut" [.intConst testLoc 5]

-- With `X = 0` the precondition fails first.
/-- info: error: assert (pre) failed -/
#guard_msgs in
#eval runProc abstractOutPgm "AbsOut" [.intConst testLoc 0]

-- Each call to an abstract procedure gives each of its output-only parameters the default of its
-- type, `0`. The postcondition, over the input, reduces and is assumed.
private def abstractFreshPgm : StrataDDM.Program :=
#strata
program Core;
procedure Any(x : int, out r : int)
spec {
  ensures [post]: int.gt(x, 0);
};
procedure TwoCalls(out a : int, out b : int)
{
  call Any(1, out a);
  call Any(1, out b);
};
procedure Distinct()
{
  var a : int;
  var b : int;
  call Any(1, out a);
  call Any(1, out b);
  check [aNeB]: a != b;
};
#end

/-- info: a = (some 0), b = (some 0) -/
#guard_msgs in
#eval runProc abstractFreshPgm "TwoCalls"

-- A call to an opaque procedure with a body runs its body under `CallMode.execute`, and its
-- contract under `CallMode.contract`, which gives the output the default of its type as for an
-- abstract procedure.
private def opaqueBodyPgm : StrataDDM.Program :=
#strata
program Core;
procedure Inc(x : int, out r : int)
spec {
  ensures [post]: int.gt(x, 0);
}
{
  r := int.add(x, 1);
};
procedure Caller(out a : int)
{
  call Inc(1, out a);
};
#end

/-- info: a = (some 2) -/
#guard_msgs in
#eval runProc opaqueBodyPgm "Caller" (opaqueProcs := ["Inc"])

/-- info: a = (some 0) -/
#guard_msgs in
#eval runProc opaqueBodyPgm "Caller" (opaqueProcs := ["Inc"]) (mode := .contract)

-- An assertion on the output of an opaque procedure run as its contract reads the default `0` the
-- contract gave the output, so it fails.
private def opaqueAssertPgm : StrataDDM.Program :=
#strata
program Core;
procedure Inc(x : int, out r : int)
{
  r := int.add(x, 1);
};
procedure Caller(out a : int)
{
  call Inc(1, out a);
  check [aIs2]: a == 2;
};
#end

/-- info: error: assert (aIs2) failed -/
#guard_msgs in
#eval runProc opaqueAssertPgm "Caller" (opaqueProcs := ["Inc"]) (mode := .contract)

-- A procedure with a body that is not opaque runs its body in both modes.
/-- info: a = (some 2) -/
#guard_msgs in
#eval runProc opaqueBodyPgm "Caller" (mode := .contract)

-- An abstract procedure runs its contract in both modes.
/-- info: a = (some 0), b = (some 0) -/
#guard_msgs in
#eval runProc abstractFreshPgm "TwoCalls" (mode := .contract)

-- `a != b` holds for some results of the two calls and not for others. The run gives both outputs
-- the default `0`, where it fails.
/-- info: error: assert (aNeB) failed -/
#guard_msgs in
#eval runProc abstractFreshPgm "Distinct"

-- `old p` of an input parameter `p` in a postcondition denotes the value of `p` at the call, as in
-- call elimination. Core's type checker rejects `old` of an input-only parameter, and `EvalM`
-- follows the reference semantics only on programs that pass it: these runs skip the check, and
-- on this program the postcondition does not reduce, so the assumption stops the run.
private def abstractOldInputPgm : StrataDDM.Program :=
#strata
program Core;
procedure Pos(p : int, out r : int)
spec {
  ensures [post]: int.gt(old p, 0);
};
procedure Caller(x : int, out a : int)
{
  call Pos(x, out a);
};
#end

/-- info: error: assume (post) condition did not reduce to bool -/
#guard_msgs in
#eval runProc abstractOldInputPgm "Caller" [.intConst testLoc 1] (typeCheck := false)

-- The same with `p = 0`.
/-- info: error: assume (post) condition did not reduce to bool -/
#guard_msgs in
#eval runProc abstractOldInputPgm "Caller" [.intConst testLoc 0] (typeCheck := false)

-- The same calls with assumptions ignored, as the Laurel command line runs them.
/-- info: a = (some 0), b = (some 0) -/
#guard_msgs in
#eval runProc abstractFreshPgm "TwoCalls" (ignoreAssumes := true)

-- A postcondition that constrains an output-only parameter: the contract gives the output the
-- default `0`, so the assumed postcondition `result == 7` stops the run. The run enforces the
-- assumption: with assumptions ignored it would end with `0`, a value the postcondition rules
-- out.
private def abstractPostOutPgm : StrataDDM.Program :=
#strata
program Core;
procedure Seven(out result : int)
spec {
  ensures [post]: result == 7;
};
#end

/-- info: error: assumption (post) is false under replay environment -/
#guard_msgs in
#eval runProc abstractPostOutPgm "Seven"

-- A procedure with the body `{ }` does nothing: as in the reference call rule
-- (`Imperative.CallEntry`), its output starts from the caller's current value of the variable it
-- is written back to, so each call leaves that variable unchanged.
private def emptyBodyPgm : StrataDDM.Program :=
#strata
program Core;
procedure Nop(out r : int)
{
};
procedure TwoNops(out a : int, out b : int)
{
  a := 1;
  b := 2;
  call Nop(out a);
  call Nop(out b);
  check [aNeB]: a != b;
};
#end

/-- info: a = (some 1), b = (some 2) -/
#guard_msgs in
#eval runProc emptyBodyPgm "TwoNops"

-- An abstract procedure with an inout parameter that no postcondition reads runs: the parameter
-- gets the default of its type, `0`, and the postcondition, over the call-time value `old X`, is
-- assumed.
private def abstractInoutPgm : StrataDDM.Program :=
#strata
program Core;
procedure Bump(inout X : int)
spec {
  requires [pre]: int.gt(X, 0);
  ensures [post]: int.gt(old X, 0);
};
#end

/-- info: X = (some 0) -/
#guard_msgs in
#eval runProc abstractInoutPgm "Bump" [.intConst testLoc 5]

-- An integer division by zero, a remainder by zero and a destructor of another constructor
-- inside a recursive function: Core leaves each value unspecified, so the kept wrappers
-- (`Program.runEntry`, through `Statement.Command.runCall`) stop there, with assertion failures
-- collected or not, and do not report a verdict on a value they would pick. Under
-- `ChoicePolicy.pickDefault`, as `laurelInterpret` runs, each entry is reported as one whose
-- outcome may rest on a picked value (`Program.mayRestOnPicked`).
private def recUnspecPgm : StrataDDM.Program :=
#strata
program Core;
datatype Lst { E(), C(h: int, t: Lst) };
rec function divR(@[cases] l : Lst) : int
{ if Lst..isE(l) then int.div(10, 0) else divR(Lst..t(l)) };
rec function modR(@[cases] l : Lst) : int
{ if Lst..isE(l) then int.mod(10, 0) else modR(Lst..t(l)) };
rec function desR(@[cases] l : Lst) : int
{ if Lst..isE(l) then Lst..h(l) else desR(Lst..t(l)) };
procedure PDivR0(out r : int) { r := divR(C(1, E())); assert [divR0]: r == 0; };
procedure PModR0(out r : int) { r := modR(C(1, E())); assert [modR0]: r == 10; };
procedure PDesR0(out r : int) { r := desR(C(1, E())); assert [desR0]: r == 0; };
#end

/-- The run of the entry `procName` of `pgm` through `Program.runEntry` in mode `.execute`, with
    `assume`s ignored and assertion failures collected (`collect`) or not: its error and the
    labels of the failures it collected. -/
private def runEntryOf (pgm : StrataDDM.Program) (procName : String) (collect : Bool) :
    String :=
  match parseAndTypeCheck pgm with
  | .error e => s!"type error: {e.message}"
  | .ok prog => match prog.run, Core.Program.Procedure.find? prog ⟨procName, ()⟩ with
    | .ok E, some p =>
      let E := { E with collectAllAssertFailures := collect, ignoreAssumes := true }
      let r := Core.Program.runEntry .execute E p 10000
      s!"error={r.error.map (fun e => toString (format e))} failures={r.assertFailures.map (·.1)}"
    | .error d, _ => s!"error: {d}"
    | _, none => "procedure not found"

/-- The entries of `pgm` that `interpretEntriesEval` under `ChoicePolicy.pickDefault`, in mode
    `.execute`, with `assume`s ignored and without precondition checks (the configuration of
    `laurelInterpret`), reports as resting on a picked value. -/
private def pickedOf (pgm : StrataDDM.Program)
    (entries : List String := ["PDivR0", "PModR0", "PDesR0"]) : String :=
  match parseAndTypeCheck pgm with
  | .error e => s!"type error: {e.message}"
  | .ok prog =>
    match Core.Program.interpretEntriesEval .execute .ignore prog
        ((entries.filterMap fun n =>
          Core.Program.Procedure.find? prog ⟨n, ()⟩)) 10000 (precondChecks := false)
        (choicePolicy := .pickDefault) with
    | .ok o => s!"picked={o.picked}"
    | .error d => s!"error: {d.message}"

/-- info: "error=(some [ERROR] nondeterministic choice unsupported in concrete evaluation) failures=[]" -/
#guard_msgs in #eval runEntryOf recUnspecPgm "PDivR0" true

/-- info: "error=(some [ERROR] nondeterministic choice unsupported in concrete evaluation) failures=[]" -/
#guard_msgs in #eval runEntryOf recUnspecPgm "PDivR0" false

/-- info: "error=(some [ERROR] nondeterministic choice unsupported in concrete evaluation) failures=[]" -/
#guard_msgs in #eval runEntryOf recUnspecPgm "PModR0" true

/-- info: "error=(some [ERROR] nondeterministic choice unsupported in concrete evaluation) failures=[]" -/
#guard_msgs in #eval runEntryOf recUnspecPgm "PModR0" false

/-- info: "error=(some [ERROR] nondeterministic choice unsupported in concrete evaluation) failures=[]" -/
#guard_msgs in #eval runEntryOf recUnspecPgm "PDesR0" true

/-- info: "error=(some [ERROR] nondeterministic choice unsupported in concrete evaluation) failures=[]" -/
#guard_msgs in #eval runEntryOf recUnspecPgm "PDesR0" false

/-- info: "picked=#[PDivR0, PModR0, PDesR0]" -/
#guard_msgs in #eval pickedOf recUnspecPgm

-- A destructor of another constructor and an integer division by zero whose values no check
-- reads (`DesUnread`, `DivUnread`: the value of `Val` reaches a variable that nothing reads) and
-- the same values read by an assertion (`DesRead`, `DivRead`). Stop mode stops at each of them,
-- but only the outcomes of the entries that read them may rest on a picked value: under
-- `ChoicePolicy.pickDefault` only `DesRead` and `DivRead` are reported (`mayRestOnPickedIn`, whose
-- rerun tracks such values instead of stopping at them).
private def unreadUnspecPgm : StrataDDM.Program :=
#strata
program Core;
datatype Opt { None(), Some(v : int) };
procedure Val(n : Opt, out r : int) { r := Opt..v(n); };
procedure Quot(d : int, out r : int) { r := int.div(5, d); };
procedure DesUnread() { var u : int; call Val(None(), out u); assert [one]: 1 == 1; };
procedure DesRead() { var u : int; call Val(None(), out u); assert [u0]: u == 0; };
procedure DivUnread() { var q : int; call Quot(0, out q); assert [one]: 1 == 1; };
procedure DivRead() { var q : int; call Quot(0, out q); assert [q0]: q == 0; };
#end

/-- info: "picked=#[DesRead, DivRead]" -/
#guard_msgs in
#eval pickedOf unreadUnspecPgm ["DesUnread", "DesRead", "DivUnread", "DivRead"]

-- A loop of 1300 iterations at run fuel 10000: the reruns that look for picked values replay it
-- once more with more run fuel when they run out of it (`Program.rerunCovering`), so the entry
-- does not rest on a picked value.
private def loop1300Pgm : StrataDDM.Program :=
#strata
program Core;
procedure Loop1300(out r : int)
{
  var i : int := 0;
  r := 0;
  while (int.lt(i, 1300)) { r := int.add(r, 1); i := int.add(i, 1); }
  assert [r1300]: r == 1300;
};
#end

/-- info: "picked=#[]" -/
#guard_msgs in #eval pickedOf loop1300Pgm ["Loop1300"]

-- Reruns that run out of run fuel, even once more with more of it, before they tell whether the
-- run rests on a picked value say so (`none`), and `interpretEntriesEval` marks such an entry
-- as one that may rest on a picked value when it finished or collected an assertion failure
-- (`markedOf`). Here the
-- run is taken as finished at run fuel 1.
private def loopOpts (E : Core.Env) : Core.EvalOpts :=
  { fuel := E.exprEnv.config.fuel, assertPolicy := .collect, assumePolicy := .ignore,
    callMode := .execute, choicePolicy := .pickDefault }

private def loopRest : Option Bool := do
  let .ok prog := parseAndTypeCheck loop1300Pgm | some false
  let .ok (_, E₀, E) := Core.Program.evalEntriesEnv prog false | some false
  Core.Program.mayRestOnPickedOf
    (Core.Program.EvalPrep.of { loopOpts E with choicePolicy := .halt } E₀) (loopOpts E) E E₀
    "Loop1300" [⟨"r", ()⟩] [] 1 { halt := none, failures := [], outputs := [] }

/-- info: none -/
#guard_msgs in
#eval loopRest

-- A function with a body, not recursive and not `inline`: an entry run from the environment of
-- the program as it is (`Program.run`, as `pyInterpret` runs) does not unfold its calls and stops
-- there; `interpretEntriesEval` unfolds them first (`inlineBodiedFunctions`) and finishes.
private def bodiedPgm : StrataDDM.Program :=
#strata
program Core;
function inc(x : int) : int { int.add(x, 1) }
procedure UseInc(out r : int) { r := inc(1); assert [r2]: r == 2; };
#end

/-- The halt of the entry `UseInc` of `bodiedPgm` run by `Program.runEntryEval` from the
    environment of the program, and the halts `interpretEntriesEval` reports. -/
private def bodiedRuns : String :=
  match parseAndTypeCheck bodiedPgm with
  | .error e => s!"type error: {e.message}"
  | .ok prog => match prog.run, Core.Program.Procedure.find? prog ⟨"UseInc", ()⟩ with
    | .ok E, some p =>
      let opts : Core.EvalOpts := { fuel := E.exprEnv.config.fuel, callMode := .execute }
      let direct := (Core.Program.runEntryEval opts E p 1000).halt.map (·.describe)
      let viaInline := match Core.Program.interpretEntriesEval .execute .ignore prog [p] 1000 with
        | .ok o => s!"{o.errors.map (fun (x : String × Core.EvalHalt) => x.2.describe)}"
        | .error d => s!"error: {d.message}"
      s!"direct={direct} inlined={viaInline}"
    | .error d, _ => s!"error: {d}"
    | _, none => "procedure not found"

/-- info: "direct=(some (an expression did not evaluate)) inlined=#[]" -/
#guard_msgs in #eval bodiedRuns

-- A postcondition that reads `old c` of an inout parameter whose argument holds a value Core
-- leaves unspecified (a division by zero, a destructor of another constructor) or a picked value
-- (`d` left unset): each outcome may rest on a picked value, as with `ensures c == 0`; with an
-- argument that holds a value (`OldValue`), it does not.
private def oldPgm : StrataDDM.Program :=
#strata
program Core;
datatype Opt { None(), Some(v : int) };
procedure Q(inout c : int) spec { ensures [qpost]: old c == 0; } { };
procedure OldDiv(out r : int) { var z : int := 0; var d : int := int.div(5, z); r := 0;
  call Q(inout d); };
procedure OldDes(out r : int) { var d : int := Opt..v(None()); r := 0; call Q(inout d); };
procedure OldUnset(out r : int) { var d : int; r := 0; call Q(inout d); };
procedure OldValue(out r : int) { var d : int := 0; r := 0; call Q(inout d); };
#end

/-- info: "picked=#[OldDiv, OldDes, OldUnset]" -/
#guard_msgs in
#eval pickedOf oldPgm ["OldDiv", "OldDes", "OldUnset", "OldValue"]

-- The same entries through `Program.runEntry` in stop mode: each stops for a picked value, but
-- `OldValue`, which finishes.
/-- info: ("error=(some [ERROR] nondeterministic choice unsupported in concrete evaluation) failures=[]",
  "error=(some [ERROR] nondeterministic choice unsupported in concrete evaluation) failures=[]",
  "error=(some [ERROR] nondeterministic choice unsupported in concrete evaluation) failures=[]",
  "error=none failures=[]") -/
#guard_msgs in
#eval (runEntryOf oldPgm "OldDiv" true, runEntryOf oldPgm "OldDes" true,
  runEntryOf oldPgm "OldUnset" true, runEntryOf oldPgm "OldValue" true)

-- An entry that runs out of run fuel after an assertion failed on a picked value (`d` unset,
-- or `5 / 0`): the rerun of `mayRestOnPickedOf` that tracks picked values runs out of run fuel
-- too before it can tell (`none`), and the entry is marked (`markedOf`): the failure may rest on
-- the picked value, and the fuel stop is reported as well.

private def fuelAfterFailPgm : StrataDDM.Program :=
#strata
program Core;
procedure FailUnset(out r : int) {
  var d : int; var i : int := 0; r := 0;
  assert [a]: d == 1;
  while (int.lt(i, 30)) { i := int.add(i, 1); }
};
procedure FailDiv(out r : int) {
  var z : int := 0; var d : int := int.div(5, z); var i : int := 0; r := 0;
  assert [a]: d == 1;
  while (int.lt(i, 30)) { i := int.add(i, 1); }
};
#end

/-- The failures, the stops and the marked entries `interpretEntriesEval` reports for the
    entry `name` of `fuelAfterFailPgm` at run fuel `fuel`, in the configuration of
    `laurelInterpret`. -/
private def fuelAfterFail (name : String) (fuel : Nat) : String :=
  match parseAndTypeCheck fuelAfterFailPgm with
  | .error e => s!"type error: {e.message}"
  | .ok prog =>
    match Core.Program.interpretEntriesEval .execute .ignore prog
        ((Core.Program.Procedure.find? prog ⟨name, ()⟩).toList) fuel (precondChecks := false)
        (choicePolicy := .pickDefault) with
    | .ok o => s!"{name}@{fuel}: failures={o.diagnostics.size + o.unmapped.size} \
                  stops={o.errors.size} picked={o.picked}"
    | .error d => s!"error: {d.message}"

/-- info: ["FailUnset@5: failures=1 stops=1 picked=#[FailUnset]", "FailUnset@6: failures=1 stops=1 picked=#[FailUnset]",
  "FailUnset@7: failures=1 stops=1 picked=#[FailUnset]", "FailUnset@8: failures=1 stops=1 picked=#[FailUnset]",
  "FailDiv@6: failures=1 stops=1 picked=#[FailDiv]", "FailDiv@8: failures=1 stops=1 picked=#[FailDiv]"] -/
#guard_msgs in
#eval [5, 6, 7, 8].map (fuelAfterFail "FailUnset") ++ [6, 8].map (fuelAfterFail "FailDiv")

-- Entries that read no picked value and run out of run fuel at 10000 (a loop of 3000
-- iterations, with an output or without, and a loop that does not end): each stops for it and
-- none is marked as one that may rest on a picked value, as in stop mode, where `Det3000`
-- finishes (`markedOf`).
private def detFuelPgm : StrataDDM.Program :=
#strata
program Core;
procedure Det3000(out r : int) {
  var i : int := 0; r := 0;
  while (int.lt(i, 3000)) { i := int.add(i, 1); }
};
procedure Det3000NoOut() {
  var i : int := 0;
  while (int.lt(i, 3000)) { i := int.add(i, 1); }
};
procedure DetInf() {
  var i : int := 0;
  while (true) { i := int.add(i, 1); }
};
#end

/-- The stops and the marked entries `interpretEntriesEval` reports for the entries of
    `detFuelPgm` at run fuel 10000, in the configuration of `laurelInterpret`, under
    `ChoicePolicy.pickDefault` (`pick`) or `ChoicePolicy.halt`. -/
private def detFuel (pick : Bool) : String :=
  match parseAndTypeCheck detFuelPgm with
  | .error e => s!"type error: {e.message}"
  | .ok prog =>
    match Core.Program.interpretEntriesEval .execute .ignore prog
        (["Det3000", "Det3000NoOut", "DetInf"].filterMap fun n =>
          Core.Program.Procedure.find? prog ⟨n, ()⟩) 10000 (precondChecks := false)
        (choicePolicy := if pick then .pickDefault else .halt) with
    | .ok o => s!"stops={o.errors.map (·.1)} picked={o.picked}"
    | .error d => s!"error: {d.message}"

/-- info: "stops=#[Det3000, Det3000NoOut, DetInf] picked=#[]" -/
#guard_msgs in #eval detFuel true

/-- info: "stops=#[DetInf] picked=#[]" -/
#guard_msgs in #eval detFuel false

-- A deterministic entry whose assertion fails on a value it computed, then runs out of run fuel
-- (`P`): the failure of `uf` and the stop "replay fuel was

-- exhausted" are reported, and the entry is marked (`markedOf`): the rerun that tracks picked
-- values runs out of run fuel before it can tell whether the failure rests on one.
private def failThenLoopPgm : StrataDDM.Program :=
#strata
program Core;
procedure P(out r : int) {
  var j : int := 0; r := 0;
  assert [uf]: r == 1;
  while (int.lt(j, 1000)) { j := int.add(j, 1); }
};
#end

/-- The failures, the stops and the marked entries `interpretEntriesEval` reports for `P` of
    `failThenLoopPgm` at run fuel `fuel`, in the configuration of `laurelInterpret`. -/
private def failThenLoop (fuel : Nat) : String :=
  match parseAndTypeCheck failThenLoopPgm with
  | .error e => s!"type error: {e.message}"
  | .ok prog =>
    match Core.Program.interpretEntriesEval .execute .ignore prog
        ((Core.Program.Procedure.find? prog ⟨"P", ()⟩).toList) fuel (precondChecks := false)
        (choicePolicy := .pickDefault) with
    | .ok o => s!"P@{fuel}: failures={o.diagnostics.size + o.unmapped.size} \
                  stops={o.errors.map (·.2.describe)} picked={o.picked}"
    | .error d => s!"error: {d.message}"

/-- info: ["P@4: failures=1 stops=#[replay fuel was exhausted] picked=#[P]",
  "P@10: failures=1 stops=#[replay fuel was exhausted] picked=#[P]",
  "P@100: failures=1 stops=#[replay fuel was exhausted] picked=#[P]"] -/

#guard_msgs in #eval [4, 10, 100].map failThenLoop

end ConcreteInterpretation

---------------------------------------------------------------------

end Core

end
