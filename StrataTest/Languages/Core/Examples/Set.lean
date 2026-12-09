/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

meta section
open Strata

---------------------------------------------------------------------
-- A Set program read from text: type checking infers the element types
-- of the Set operators, and the SMT encoding proves the assertions.
private def setPgm :=
#strata
program Core;

procedure SetOps()
{
  assert [contains_inserted]: Set.contains(Set.insert(Set.empty<int>(), 1), 1);
  assert [not_in_empty]: !Set.contains(Set.empty<int>(), 1);
  assert [removed]:
    !Set.contains(Set.remove(Set.insert(Set.empty<int>(), 1), 1), 1);
  assert [in_union]:
    Set.contains(Set.union(Set.insert(Set.empty<int>(), 1),
                           Set.insert(Set.empty<int>(), 2)), 2);
  assert [in_intersect]:
    Set.contains(Set.intersect(Set.insert(Set.empty<int>(), 1),
                               Set.insert(Set.empty<int>(), 1)), 1);
  assert [not_in_difference]:
    !Set.contains(Set.difference(Set.insert(Set.empty<int>(), 1),
                                 Set.insert(Set.empty<int>(), 1)), 1);
};
#end

/-- info: true -/
#guard_msgs in
-- No errors in translation.
#eval TransM.run Inhabited.default (translateProgram setPgm) |>.snd |>.isEmpty

/--
info: [Strata.Core] Type checking succeeded.

---
info:
Obligation: contains_inserted
Property: assert
Result: ✅ pass

Obligation: not_in_empty
Property: assert
Result: ✅ pass

Obligation: removed
Property: assert
Result: ✅ pass

Obligation: in_union
Property: assert
Result: ✅ pass

Obligation: in_intersect
Property: assert
Result: ✅ pass

Obligation: not_in_difference
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify setPgm

---------------------------------------------------------------------
-- Two sets with the same members are equal under both SMT encodings: the default
-- encoding states it as the extensionality axiom of `Set.contains`, and the array
-- encoding gets it from the theory of arrays. The axiom is triggered on its witness
-- `Set#diff(s, t)`, and the encoder adds its instance at the two sets the goal compares,
-- which puts that term in the query, so cvc5 and z3 prove the goal in their default
-- configuration. The tests run quietly, so they pin the verdicts and not the models the
-- solver chooses.
private def setExtPgm :=
#strata
program Core;

procedure SetExt(s : Set int, t : Set int)
{
  assume [same_members]: (forall x : int :: Set.contains(s, x) == Set.contains(t, x));
  assert [ext]: s == t;
};
#end

/--
info:
Obligation: ext
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify setExtPgm (options := .quiet)

/--
info:
Obligation: ext
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify setExtPgm (options := { Core.VerifyOptions.quiet with solver := "z3" })

/--
info:
Obligation: ext
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify setExtPgm
  (options := { Core.VerifyOptions.quiet with
    solver := "z3", solverOptions := #[("smt.mbqi", "true")] })

/--
info:
Obligation: ext
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify setExtPgm
  (options := { Core.VerifyOptions.quiet with useArrayTheory := true })

/-- The asserted formulas, in the queries written for `pgm` under `options`, that state
    extensionality: the quantified formulas that mention its witness `Set#diff`. -/
private def extensionalityAsserts (pgm : StrataDDM.Program)
    (options : Core.VerifyOptions := .quiet) : IO Unit := do
  let vcDir : System.FilePath := "_test_vcs_set_extensionality"
  if ← vcDir.pathExists then
    IO.FS.removeDirAll vcDir
  IO.FS.createDirAll vcDir
  let _ ← Strata.Core.verify pgm (options := { options with
    skipSolver := true, vcDirectory := vcDir, alwaysGenerateSMT := true })
  for e in ← vcDir.readDir do
    if e.fileName.endsWith ".smt2" then
      for line in (← IO.FS.readFile e.path).splitOn "\n" do
        if line.startsWith "(assert (forall" && (line.splitOn "Set?hdiff").length > 1 then
          IO.println line
  IO.FS.removeDirAll vcDir

/--
info: (assert (forall (($__bv0 ($__Strata_Set Int)) ($__bv1 ($__Strata_Set Int))) (! (=> (= (|$__mono#Set.contains#int| $__bv0 (|$__mono#Set?hdiff#int| $__bv0 $__bv1)) (|$__mono#Set.contains#int| $__bv1 (|$__mono#Set?hdiff#int| $__bv0 $__bv1))) (= $__bv0 $__bv1)) :pattern ((|$__mono#Set?hdiff#int| $__bv0 $__bv1)))))
-/
#guard_msgs in
#eval extensionalityAsserts setExtPgm

-- Under the array encoding `Set.contains` is `select`, so no axiom is sent.
#guard_msgs in
#eval extensionalityAsserts setExtPgm { Core.VerifyOptions.quiet with useArrayTheory := true }

---------------------------------------------------------------------
-- The axiom is withheld from a query whose sets occur only as arguments of the `Set`
-- membership operations, where it cannot change the answer, so a false assertion about
-- membership keeps its counterexample. Any other occurrence of a set sends it: an equality
-- between sets, in the goal or in a program axiom, a set given to a user function, a
-- datatype with a set field or a map of sets.
private def setMembershipOnlyPgm :=
#strata
program Core;

procedure MembershipOnly(s : Set int)
{
  assert [contains_free]: Set.contains(s, 1);
};
#end

/--
info:
Obligation: contains_free
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify setMembershipOnlyPgm (options := .quiet)

#guard_msgs in
#eval extensionalityAsserts setMembershipOnlyPgm

/-- The number of extensionality axioms in the queries written for `pgm`. -/
private def extensionalityCount (pgm : StrataDDM.Program) : IO Unit := do
  let vcDir : System.FilePath := "_test_vcs_set_extensionality_count"
  if ← vcDir.pathExists then
    IO.FS.removeDirAll vcDir
  IO.FS.createDirAll vcDir
  let _ ← Strata.Core.verify pgm (options := { Core.VerifyOptions.quiet with
    skipSolver := true, vcDirectory := vcDir, alwaysGenerateSMT := true })
  let mut n := 0
  for e in ← vcDir.readDir do
    if e.fileName.endsWith ".smt2" then
      for line in (← IO.FS.readFile e.path).splitOn "\n" do
        if line.startsWith "(assert (forall" && (line.splitOn "Set?hdiff").length > 1 then
          n := n + 1
  IO.FS.removeDirAll vcDir
  IO.println s!"extensionality axioms: {n}"

-- A user function over sets need not respect equal membership.
private def setUserFunctionPgm :=
#strata
program Core;

function f(s : Set int) : int;

procedure UserFunction(s1 : Set int, s2 : Set int)
{
  assume [same]: (forall x : int :: Set.contains(s1, x) == Set.contains(s2, x));
  assert [f_eq]: f(s1) == f(s2);
};
#end

/-- info: extensionality axioms: 1 -/
#guard_msgs in
#eval extensionalityCount setUserFunctionPgm

/--
info:
Obligation: f_eq
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify setUserFunctionPgm
  (options := { Core.VerifyOptions.quiet with
    solver := "z3", solverOptions := #[("smt.mbqi", "true")] })

-- An equality between sets in a program axiom.
private def setAxiomEqPgm :=
#strata
program Core;

const S : Set int;
const T : Set int;
axiom [s_is_t_plus_1]: S == Set.insert(T, 1);

procedure AxiomEq()
{
  assert [one]: Set.contains(S, 2);
};
#end

/-- info: extensionality axioms: 1 -/
#guard_msgs in
#eval extensionalityCount setAxiomEqPgm

-- A datatype with a set field: two boxes whose items have the same members are equal,
-- which only the axiom proves.
private def setDatatypePgm :=
#strata
program Core;

datatype Box () { MkBox(items: Set int) };

procedure InDatatype(b1 : Box, b2 : Box)
{
  assume [same]: (forall x : int ::
    Set.contains(Box..items(b1), x) == Set.contains(Box..items(b2), x));
  assert [boxes_eq]: b1 == b2;
};
#end

/-- info: extensionality axioms: 1 -/
#guard_msgs in
#eval extensionalityCount setDatatypePgm

/--
info:
Obligation: boxes_eq
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify setDatatypePgm
  (options := { Core.VerifyOptions.quiet with
    solver := "z3", solverOptions := #[("smt.mbqi", "true")] })

-- A datatype that holds a set only through another datatype declared after it in the same
-- mutual block (`Outer` through `Inner`) holds sets too, so a query with a term of its sort
-- keeps the axiom although its goal is about membership only.
private def setMutualDatatypePgm :=
#strata
program Core;

datatype Outer { MkOuter(inner: Inner) }
datatype Inner { MkInner(items: Set int), Wrap(o: Outer) };

procedure ThroughMutual(s : Set int, o1 : Outer, o2 : Outer)
{
  assume [same]: o1 == o2;
  assert [mem]: Set.contains(s, 1);
};
#end

/-- info: extensionality axioms: 1 -/
#guard_msgs in
#eval extensionalityCount setMutualDatatypePgm

-- A map of sets, here only read: the map itself has a sort that holds sets.
private def setMapValuePgm :=
#strata
program Core;

procedure InMap(m : Map int (Set int))
{
  assert [mapped]: Set.contains(m[0], 1);
};
#end

/-- info: extensionality axioms: 1 -/
#guard_msgs in
#eval extensionalityCount setMapValuePgm

-- A sequence of sets, here only read.
private def setSequencePgm :=
#strata
program Core;

procedure InSequence(q : Sequence (Set int))
{
  assert [sequenced]: Set.contains(Sequence.select!(q, 0), 1);
};
#end

/-- info: extensionality axioms: 1 -/
#guard_msgs in
#eval extensionalityCount setSequencePgm

-- Sets under a quantifier and in an `ite`, still only in membership positions: the
-- axiom is withheld. The first goal is false (any `b` with an empty chosen set is a
-- counterexample), and it keeps its counterexample; the second is valid and still passes.
private def setIteQuantPgm :=
#strata
program Core;

procedure IteQuant(s : Set int, t : Set int, b : bool)
{
  assert [all_in]: (forall x : int :: Set.contains(if b then s else t, x));
  assert [inserted]: Set.contains(Set.insert(if b then s else t, 1), 1);
};
#end

/-- info: extensionality axioms: 0 -/
#guard_msgs in
#eval extensionalityCount setIteQuantPgm

/--
info:
Obligation: all_in
Property: assert
Result: ❌ fail

Obligation: inserted
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify setIteQuantPgm (options := .quiet)

/-- The number of universally quantified asserted formulas in the queries written for
    `pgm`. -/
private def quantifiedCount (pgm : StrataDDM.Program) : IO Unit := do
  let vcDir : System.FilePath := "_test_vcs_set_quantified_count"
  if ← vcDir.pathExists then
    IO.FS.removeDirAll vcDir
  IO.FS.createDirAll vcDir
  let _ ← Strata.Core.verify pgm (options := { Core.VerifyOptions.quiet with
    skipSolver := true, vcDirectory := vcDir, alwaysGenerateSMT := true })
  let mut n := 0
  for e in ← vcDir.readDir do
    if e.fileName.endsWith ".smt2" then
      for line in (← IO.FS.readFile e.path).splitOn "\n" do
        if line.startsWith "(assert (forall" then
          n := n + 1
  IO.FS.removeDirAll vcDir
  IO.println s!"quantified asserts: {n}"

-- A program axiom of the same shape as extensionality is the user's: it is never taken for
-- the factory axiom, so it reaches the query, and the factory axiom does too, since the
-- program axiom equates sets.
private def setUserExtShapePgm :=
#strata
program Core;

axiom [user_ext]: (forall s : Set int, t : Set int ::
  (Set.contains(s, 1) == Set.contains(t, 1)) ==> s == t);

procedure UserExtShape(s : Set int)
{
  assert [one]: Set.contains(s, 1);
};
#end

/-- info: quantified asserts: 2 -/
#guard_msgs in
#eval quantifiedCount setUserExtShapePgm

-- A comparison of sets under a quantifier gets no instance, since its sets mention the
-- bound variable; only the quantified axiom applies to it. The goal needs extensionality
-- at every `x`, so it is out of e-matching's reach and only model-based instantiation
-- proves it.
private def setUnderBinderPgm :=
#strata
program Core;

procedure UnderBinder(s : Set int, t : Set int)
{
  assume [same_members]: (forall x : int :: Set.contains(s, x) == Set.contains(t, x));
  assert [all_eq]: (forall x : int :: Set.insert(s, x) == Set.insert(t, x));
};
#end

/--
info:
Obligation: all_eq
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Strata.Core.verify setUnderBinderPgm (options := .quiet)

/--
info:
Obligation: all_eq
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify setUnderBinderPgm
  (options := { Core.VerifyOptions.quiet with
    solver := "z3", solverOptions := #[("smt.mbqi", "true")] })

-- A set given as the element of a set of sets is not in a membership position: the outer
-- set's membership does not respect equal membership of its elements, so the axiom is
-- sent, at both set sorts, and the goal, valid under extensionality, is proved.
private def setNestedPgm :=
#strata
program Core;

procedure Nested(S : Set (Set int), s1 : Set int, s2 : Set int)
{
  assume [same]: (forall x : int :: Set.contains(s1, x) == Set.contains(s2, x));
  assume [in1]: Set.contains(S, s1);
  assert [in2]: Set.contains(S, s2);
};
#end

/-- info: extensionality axioms: 2 -/
#guard_msgs in
#eval extensionalityCount setNestedPgm

/--
info:
Obligation: in2
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify setNestedPgm
  (options := { Core.VerifyOptions.quiet with
    solver := "z3", solverOptions := #[("smt.mbqi", "true")] })

-- Under incremental solving, the instances at the compared sets mention a havocked local,
-- so the solver is told the path's variables before the axioms.
private def setHavocPgm :=
#strata
program Core;

procedure HavocLocal(s : Set int)
{
  var u : Set int;
  havoc u;
  assume [same]: (forall x : int :: Set.contains(u, x) == Set.contains(s, x));
  assert [ueq]: u == s;
};
#end

/--
info:
Obligation: ueq
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify setHavocPgm
  (options := { Core.VerifyOptions.quiet with incremental := true })

/--
info:
Obligation: ueq
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify setHavocPgm
  (options := { Core.VerifyOptions.quiet with incremental := true, solver := "z3" })

-- The same holds for the batch encoder that parallel discharge uses.
/--
info:
Obligation: ueq
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify setHavocPgm
  (options := { Core.VerifyOptions.quiet with parallelWorkers := 2 })

-- A recursive datatype with no set field does not hold sets: a membership-only goal over
-- it still has the axiom withheld and keeps its counterexample. (The selector's own
-- precondition, that `l` is a `Cons`, fails too.)
private def setRecursiveDatatypePgm :=
#strata
program Core;

datatype IntList () { Nil(), Cons(hd: int, tl: IntList) };

procedure ListMember(s : Set int, l : IntList)
{
  assert [mem]: Set.contains(s, IntList..hd(l));
};
#end

/-- info: extensionality axioms: 0 -/
#guard_msgs in
#eval extensionalityCount setRecursiveDatatypePgm

/--
info:
Obligation: assert_mem_calls_IntList..hd_0
Property: assert
Result: ❌ fail

Obligation: mem
Property: assert
Result: ❌ fail
-/
#guard_msgs in
#eval Strata.Core.verify setRecursiveDatatypePgm (options := .quiet)

-- The witness of extensionality is named `Set#diff`, which no program can write, so a
-- program may still declare a function of its own named `Set.diff`.
private def userSetDiffPgm :=
#strata
program Core;

function Set.diff(x : int) : int;

procedure UserSetDiff()
{
  assert [t]: Set.diff(1) == Set.diff(1);
};
#end

/--
info:
Obligation: t
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify userSetDiffPgm (options := .quiet)

-- The other side of sending the axiom: a false goal that compares sets carries the
-- quantified axiom, so at default settings the solvers answer `unknown` instead of finding
-- a counterexample. That `unknown` (measured with cvc5 1.3.4 and z3 4.12.6) comes from the
-- solvers' quantifier heuristics, so a new solver version may change it to `fail` or a
-- timeout, which may be re-pinned; it must never become `pass`, since the goal is false.
private def setFalseEqPgm :=
#strata
program Core;

procedure FalseEq(s : Set int, t : Set int)
{
  assert [eq]: s == t;
};
#end

/--
info:
Obligation: eq
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Strata.Core.verify setFalseEqPgm (options := .quiet)

/--
info:
Obligation: eq
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Strata.Core.verify setFalseEqPgm (options := { Core.VerifyOptions.quiet with solver := "z3" })

-- The decision to send the axiom is made for the whole query: a set used outside a
-- membership position anywhere in it, here a datatype with a set field or an assumed set
-- equality, sends the axiom, and a false goal that does not involve sets then reports
-- `unknown` at default settings. Its `fail` would not be guaranteed without the axiom, which
-- is why the axiom is sent. The versions and re-pinning rule of `setFalseEqPgm` apply.
private def setUnrelatedDatatypePgm :=
#strata
program Core;

datatype State () { MkState(items: Set int, count: int) };

procedure CountZero(st : State)
{
  assert [count_zero]: State..count(st) == 0;
};
#end

/--
info:
Obligation: count_zero
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Strata.Core.verify setUnrelatedDatatypePgm (options := .quiet)

/--
info:
Obligation: count_zero
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Strata.Core.verify setUnrelatedDatatypePgm
  (options := { Core.VerifyOptions.quiet with solver := "z3" })

private def setUnrelatedAssumePgm :=
#strata
program Core;

procedure Positive(s : Set int, t : Set int, x : int)
{
  assume [same]: s == t;
  assert [pos]: int.gt(x, 0);
};
#end

/--
info:
Obligation: pos
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Strata.Core.verify setUnrelatedAssumePgm (options := .quiet)

/--
info:
Obligation: pos
Property: assert
Result: ❓ unknown
-/
#guard_msgs in
#eval Strata.Core.verify setUnrelatedAssumePgm
  (options := { Core.VerifyOptions.quiet with solver := "z3" })

-- The same holds in the satisfiability direction: a `cover` passes when the solver finds a
-- state that reaches it, and without the axiom such a state may have two different sets with
-- the same members, which Core rules out. So a query that gets the axiom reports `unknown`
-- at default settings on a reachable `cover`, even one that does not involve sets.
private def setCoverPgm :=
#strata
program Core;

procedure CoverEq(s : Set int, t : Set int, x : int)
{
  assume [same]: s == t;
  cover [reach_pos]: int.gt(x, 0);
};
#end

/--
info:
Obligation: reach_pos
Property: cover
Result: ❓ unknown
-/
#guard_msgs in
#eval Strata.Core.verify setCoverPgm (options := .quiet)

-- A set variable assigned in branches is defined as an `ite` of the two sets. The
-- definition stands wherever the variable occurs, here only as the set of `Set.contains`,
-- so the axiom is withheld: the false assertion keeps its counterexample and the
-- reachable `cover` passes.
private def setBranchDefPgm :=
#strata
program Core;

procedure BranchDef(s : Set int, u : Set int, b : bool)
{
  var t : Set int;
  if (b) { t := s; } else { t := u; }
  assert [mem]: Set.contains(t, 1);
  cover [cv]: Set.contains(t, 1);
};
#end

/-- info: extensionality axioms: 0 -/
#guard_msgs in
#eval extensionalityCount setBranchDefPgm

/--
info:
Obligation: mem
Property: assert
Result: ❌ fail

Obligation: cv
Property: cover
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify setBranchDefPgm (options := .quiet)

-- Definitions read through other definitions are checked the same way: `t2`'s body holds
-- `t1` in a branch, so the axiom is still withheld. Below the top of a body the check is
-- the usual one, so a set given to a user function there sends the axiom.
private def setChainedDefPgm :=
#strata
program Core;

procedure ChainedDef(s : Set int, u : Set int, b : bool)
{
  var t1 : Set int;
  var t2 : Set int;
  t1 := s;
  if (b) { t2 := t1; } else { t2 := u; }
  assert [mem]: Set.contains(t2, 1);
};
#end

/-- info: extensionality axioms: 0 -/
#guard_msgs in
#eval extensionalityCount setChainedDefPgm

private def setDefUserFunctionPgm :=
#strata
program Core;

function g(s : Set int) : Set int;

procedure DefUserFunction(s : Set int, u : Set int, b : bool)
{
  var t : Set int;
  if (b) { t := g(s); } else { t := u; }
  assert [mem]: Set.contains(t, 1);
};
#end

/-- info: extensionality axioms: 1 -/
#guard_msgs in
#eval extensionalityCount setDefUserFunctionPgm

---------------------------------------------------------------------
-- Only four sets of booleans exist, so five pairwise-distinct `Set bool` values are
-- inconsistent and `assert false` holds. The one axiom that bounds them is the
-- extensionality of `Set.contains`, which the query gets although the program never asks
-- for a member: it compares sets of type `Set bool`. With the axiom, the encoder sends its
-- instance at each pair of compared sets, so both solvers prove the assertion at their
-- default settings.
-- (cvc5 and z3 both define a sort named `Set`; the encoder emits Strata's under another
-- name, as the extensionality axiom printed above shows.)
private def setCardPgm :=
#strata
program Core;

procedure SetCard(a : Set bool, b : Set bool, c : Set bool, d : Set bool, e : Set bool)
{
  assume [pairwise_distinct]: !(a == b) && !(a == c) && !(a == d) && !(a == e) && !(b == c) &&
    !(b == d) && !(b == e) && !(c == d) && !(c == e) && !(d == e);
  assert [unreachable]: false;
};
#end

/-- info: extensionality axioms: 1 -/
#guard_msgs in
#eval extensionalityCount setCardPgm

/--
info:
Obligation: unreachable
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify setCardPgm (options := .quiet)

/--
info:
Obligation: unreachable
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify setCardPgm (options := { Core.VerifyOptions.quiet with solver := "z3" })

/--
info:
Obligation: unreachable
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify setCardPgm
  (options := { Core.VerifyOptions.quiet with
    solver := "z3", solverOptions := #[("smt.mbqi", "true")] })

-- The same through a datatype with a set field: five pairwise-distinct boxes hold five
-- pairwise-distinct sets of booleans, although the program mentions no set.
private def setCardDatatypePgm :=
#strata
program Core;

datatype BoolBox () { MkBoolBox(bools: Set bool) };

procedure SetCardDatatype(a : BoolBox, b : BoolBox, c : BoolBox, d : BoolBox, e : BoolBox)
{
  assume [pairwise_distinct]: !(a == b) && !(a == c) && !(a == d) && !(a == e) && !(b == c) &&
    !(b == d) && !(b == e) && !(c == d) && !(c == e) && !(d == e);
  assert [unreachable]: false;
};
#end

/-- info: extensionality axioms: 1 -/
#guard_msgs in
#eval extensionalityCount setCardDatatypePgm

/--
info:
Obligation: unreachable
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify setCardDatatypePgm
  (options := { Core.VerifyOptions.quiet with
    solver := "z3", solverOptions := #[("smt.mbqi", "true")] })

-- The same through a polymorphic datatype used at `bool`: its field type mentions the
-- type parameter, which the check matches against the instance.
private def setCardPolyDatatypePgm :=
#strata
program Core;

datatype Box (a : Type) { MkBox(items: Set a) };

procedure SetCardPolyDatatype(a : Box bool, b : Box bool, c : Box bool, d : Box bool,
    e : Box bool)
{
  assume [pairwise_distinct]: !(a == b) && !(a == c) && !(a == d) && !(a == e) && !(b == c) &&
    !(b == d) && !(b == e) && !(c == d) && !(c == e) && !(d == e);
  assert [unreachable]: false;
};
#end

/-- info: extensionality axioms: 1 -/
#guard_msgs in
#eval extensionalityCount setCardPolyDatatypePgm

/--
info:
Obligation: unreachable
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Core.verify setCardPolyDatatypePgm
  (options := { Core.VerifyOptions.quiet with
    solver := "z3", solverOptions := #[("smt.mbqi", "true")] })

-- Comparing sets of sets needs extensionality at both element types: the axiom at
-- `Set bool` mentions sets of booleans, so the query gets the axiom at `bool` as well.
private def setOfSetsEqPgm :=
#strata
program Core;

procedure SetOfSetsEq(s : Set (Set bool), t : Set (Set bool))
{
  assert [eq]: s == t;
};
#end

/-- info: extensionality axioms: 2 -/
#guard_msgs in
#eval extensionalityCount setOfSetsEqPgm

-- Under the array encoding a set is an array, extensional by itself, and no axiom is sent.
#guard_msgs in
#eval extensionalityAsserts setCardPgm { Core.VerifyOptions.quiet with useArrayTheory := true }
