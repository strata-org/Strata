/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core.DDMTransform.ASTtoCST
meta import Strata.Languages.Core.DDMTransform.Translate
meta import StrataTest.Languages.Core.Tests.RandomPrograms
meta import StrataTest.Languages.Core.Tests.ReparseTestUtils

/-! # The random programs are well-formed, and survive printing and parsing

Every program of `generate` without `full` is well-typed by construction, so each must
type-check; and every program of `generate` is built as the DDM translation builds programs, so
printing it with `Core.formatProgram` and parsing the text must give the same program back, up
to metadata and expression locations. A program that fails either is a bug in the generator, or
in Core's type checker, printer, parser or translation. The tests check both on seeds 0 to 199,
show the program of one seed, check that programs of one, two and three procedures are
about equally common, and check that every kind of statement, guard and operator the
generator documents occurs, and that no program repeats an assertion label. A `full` program
need not type-check: of the `full` programs of seeds 0 to 299, the tests check that they survive
printing and parsing, and that every kind the generator documents for them occurs, the shapes of
the shapes printing and reading back have to get right among them, and an input and an output of
one name typed `int` and its alias. -/

meta section

namespace Core.RandomProgramsTest

open Core.RandomPrograms

/-- `text`, as `Core.formatProgram` prints a program, header included, parsed and translated. -/
def parse (text : String) : IO (Except String Program) :=
  if text.startsWith "program Core;" then Strata.Test.CoreReparse.parseAndTranslate text
  else return .error "no `program Core;` header"

/-- `c` with empty metadata. -/
def cmdNoMd : Command → Command
  | .cmd c => .cmd (match c with
    | .init x ty e _ => .init x ty e #[]
    | .set x e _ => .set x e #[]
    | .assert l e _ => .assert l e #[]
    | .assume l e _ => .assume l e #[]
    | .cover l e _ => .cover l e #[])
  | c => c

mutual
/-- `s` with empty metadata, its commands' included. -/
def stmtNoMd : Statement → Statement
  | .cmd c => .cmd (cmdNoMd c)
  | .block l b _ => .block l (stmtsNoMd b) #[]
  | .ite c t f _ => .ite c (stmtsNoMd t) (stmtsNoMd f) #[]
  | .exit l _ => .exit l #[]
  | s => s

/-- `ss` with empty metadata. -/
def stmtsNoMd : List Statement → List Statement
  | [] => []
  | s :: ss => stmtNoMd s :: stmtsNoMd ss
end

/-- `p` with empty metadata and every expression's location erased (`Core.eraseLocs`): the
    translation fills both with source positions, and the generator with placeholders. -/
def noMd (p : Program) : Program :=
  { decls := p.decls.map fun
      | .proc q _ =>
        let q := Procedure.mapExprs eraseLocs q
        let checks (cs : ListMap String Procedure.Check) :=
          cs.map fun (l, c) => (l, { c with md := #[] })
        .proc { q with
          spec := { preconditions := checks q.spec.preconditions,
                    postconditions := checks q.spec.postconditions }
          body := match q.body with
          | .structured ss o => .structured (stmtsNoMd ss) o
          | .cfg g o =>
            .cfg (DetCFG.stripMetaData
              (DetCFG.mapCmdsGuards g (cmdNoMd ∘ Command.mapExpr eraseLocs) eraseLocs)) o
          | b => b } #[]
      | .type t _ => .type t #[]
      | d => d }

/-- Where `q` first differs from `p`: in the header, contract or body of a procedure, in
    another declaration, or in the number of declarations. -/
def firstDifference (p q : Program) : String :=
  match (p.decls.zip q.decls).find? fun (d, e) => d != e with
  | some (.proc a _, .proc b _) =>
    let part := if a.header != b.header then "header" else if a.spec != b.spec then "contract"
      else "body"
    s!"the {part} of procedure {repr a.header.name.name}"
  | some _ => "a declaration"
  | none => "the number of declarations"

/-- The seeds `first`, …, `first + count - 1` whose program, `full` or not, does not
    type-check (only checked when it is not `full`), or does not come back the same from
    printing and parsing, each with what went wrong. -/
def illFormed (first count : Nat) (full := false) : IO (List (Nat × String)) := do
  let mut bad := []
  for seed in [first:first + count] do
    let p := generate seed (full := full)
    let typeError := if full then none else match Core.typeCheck .quiet p with
      | .error e => some e.message
      | .ok _ => none
    if let some e := typeError then
      bad := bad ++ [(seed, e)]
    else match ← parse (toString (Strata.Core.formatProgram p)) with
      | .error e => bad := bad ++ [(seed, e)]
      | .ok q => unless noMd q == noMd p do
        bad := bad ++ [(seed, s!"printed and parsed, {firstDifference (noMd p) (noMd q)} differs")]
  return bad

/-- info: [] -/
#guard_msgs in
#eval illFormed 0 200

/-- info: program Core;

procedure p0 (a : bool)
{
  assert [a0]: a;
};
procedure p1 (a : bool, b : int)
{
  assert [a1]: int.le(b, b);
};
-/
#guard_msgs in
#eval IO.println (Strata.Core.formatProgram (generate 118))

/-- The number of programs of one, two and three procedures among seeds 0 to 299. Each is
    about a hundred; if `GenState.ofSeed` kept the first random number, every program would
    have three procedures. -/
def procedureCounts : List Nat :=
  let lengths := (List.range 300).map fun seed => (generate seed).decls.length
  [1, 2, 3].map lengths.count

#guard procedureCounts.all (· ≥ 80)

/-- `e` and its subexpressions. -/
def subexprs : Expression.Expr → List Expression.Expr :=
  Lambda.LExpr.Traversal.visitDFS .preorder ([·])

/-- The kinds of operator and expression in `e`: each operator's name, `ite`, `==`, `forall`
    and `exists`. -/
def exprKinds (e : Expression.Expr) : List String :=
  (subexprs e).filterMap fun
    | .op _ o _ => some o.name
    | .ite .. => some "ite"
    | .eq .. => some "=="
    | .quant _ .all .. => some "forall"
    | .quant _ .exist .. => some "exists"
    | _ => none

/-- The kinds of statement and guard in `s`, and of expression in them. -/
partial def stmtKinds : Statement → List String
  | .init _ _ (.det e) _ => "init" :: exprKinds e
  | .init _ _ .nondet _ => ["init without a value"]
  | .set _ e _ => "set" :: exprKinds e
  | .havoc _ _ => ["havoc"]
  | .assert _ e _ => "assert" :: exprKinds e
  | .assume _ (.const _ (.boolConst false)) _ => ["assume false"]
  | .assume _ e _ => "assume" :: exprKinds e
  | .ite (.det (.const _ (.boolConst _))) t f _ => "if on a constant" :: (t ++ f).flatMap stmtKinds
  | .ite (.det c) t f _ => "if" :: (exprKinds c ++ (t ++ f).flatMap stmtKinds)
  | .ite .nondet t f _ => "if nondeterministic" :: (t ++ f).flatMap stmtKinds
  | .block _ b _ => "block" :: b.flatMap stmtKinds
  | .exit _ _ => ["exit"]
  | _ => []

/-- The procedures of `p`. -/
def procedures (p : Program) : List Procedure :=
  p.decls.filterMap fun | .proc q _ => some q | _ => none

/-- The structured bodies of `p`. -/
def bodies (p : Program) : List (List Statement) :=
  (procedures p).filterMap fun q => match q.body with | .structured ss _ => some ss | _ => none

/-- The kinds the module documentation promises, missing from every program of seeds 0 to
    199: a weight dropped to zero, or a case lost in a refactoring, shows here. A kind that
    another case also makes shows only when every case making it is lost: a constant guard and
    `assume false` (a literal leaf), `if` and `==` (the guard `v == v`), `Int.Neg` (a negative
    literal), `Bool.Not` (`!=`). -/
def missingKinds : List String :=
  let seen := (List.range 200).flatMap fun seed => (bodies (generate seed)).flatten.flatMap stmtKinds
  let ops := [intAddOp, intSubOp, intMulOp, intNegOp, intDivOp, intModOp, intDivTOp, intModTOp,
    intLtOp, intLeOp, intGtOp, intGeOp, boolNotOp, boolAndOp, boolOrOp, boolImpliesOp,
    boolEquivOp].filterMap fun | .op _ o _ => some o.name | _ => none
  (["init", "init without a value", "set", "havoc", "assert", "assume", "assume false", "if",
    "if on a constant", "if nondeterministic", "block", "exit", "ite", "=="] ++ ops).filter
    (!seen.contains ·)

/-- info: [] -/
#guard_msgs in
#eval missingKinds

/-- The seeds among 0 to 199 whose program repeats an assertion label. -/
def repeatedLabels : List Nat :=
  (List.range 200).filter fun seed =>
    let labels := ((bodies (generate seed)).flatMap Statements.collectAssertIds).map (·.label)
    labels.eraseDups.length != labels.length

#guard repeatedLabels.isEmpty

/-- info: [] -/
#guard_msgs in
#eval illFormed 0 300 (full := true)

/-- The kinds of header, body, transfer, contract clause and command of `q`, and of expression
    in it, that the generator documents for a `full` program, among them the shapes printing and
    reading back have to get right: an output of its own listed before an inout parameter, a
    reference to an input and an output of one name and two types that carries the input's type,
    a map update keyed by a lookup, other than the right side of an assignment `x := x[k := v]`,
    which prints as `x[k] := v`, and such an assignment. Of such an input and output, they
    include whether the types are `int` and its alias, and whether a reference to the name
    carries the input's type or the output's. -/
def fullKinds (q : Procedure) : List String :=
  let inout := List.contains q.header.inputs
  let own (o : CoreIdent × Lambda.LMonoTy) := !q.header.inputs.any (·.1 == o.1)
  let refs := procCollect Lambda.LExpr.freeVars (fun _ => []) q
  let twoTypes (o : CoreIdent × Lambda.LMonoTy) : List String :=
    match List.find? (·.1 == o.1) q.header.inputs with
    | some (_, ity) =>
      let tys := refs.filterMap fun (x, ty) => if x == o.1 then ty else none
      (if resolved ity == resolved o.2 then ["alias and its type"] else []) ++
        (if tys.contains ity then ["reference of the input's type"] else []) ++
        (if tys.contains o.2 then ["reference of the output's type"] else [])
    | none => []
  let header := q.header.outputs.flatMap fun o =>
    if inout o then ["inout"] else if own o then []
    else "output named like an input" :: twoTypes o
  let order := if (q.header.outputs.dropWhile (!own ·)).any inout then ["output before inout"]
    else []
  let transfer : Imperative.DetTransferCmd String Expression → String
    | .finish _ => "return"
    | .condGoto (.const _ (.boolConst true)) l l' _ => if l == l' then "goto" else "branch"
    | .condGoto (.fvar _ x _) .. =>
      if x.name.startsWith nondetChoicePrefix then "goto a, b" else "branch"
    | _ => "branch"
  let body := match q.body with
    | .structured _ o => ["structured", if o then "opaque" else "transparent"]
    | .cfg g o => ["cfg", if o then "opaque" else "transparent"] ++
        g.blocks.map (transfer ·.2.transfer)
    | .abstract => []
  let clause (kind : String) (c : String × Procedure.Check) :=
    if c.2.attr matches .Free then s!"free {kind}" else s!"checked {kind}"
  let clauses := q.spec.preconditions.map (clause "precondition") ++
    q.spec.postconditions.map (clause "postcondition")
  let covers := (bodyCmds q.body).filterMap fun | .cmd (.cover ..) => some "cover" | _ => none
  let selfUpdates := (bodyCmds q.body).filterMap fun
    | .cmd (.set x (.det e@(.app _ (.app _ (.app _ u (.fvar _ y _)) _) _)) _) =>
      if y == x && u == coreOpExpr (.map .Update) then some e else none
    | _ => none
  let lookupKeyed (e : Expression.Expr) : Option String :=
    match e with
    | .app _ (.app _ (.app _ u _) (.app _ (.app _ g _) _)) _ =>
      if u == coreOpExpr (.map .Update) && g == coreOpExpr (.map .Select) &&
        !selfUpdates.contains e then some "update keyed by a lookup" else none
    | _ => none
  let selfUpdate := if selfUpdates.isEmpty then [] else ["assignment x := x[k := v]"]
  header ++ order ++ body ++ clauses ++ covers ++ selfUpdate ++
    procCollect (fun e => exprKinds e ++ (subexprs e).filterMap lookupKeyed) (fun _ => []) q

/-- The kinds `fullKinds` names, and the operators the generator documents for a `full`
    program, missing from every `full` program of seeds 0 to 299, as `missingKinds` checks the
    others. -/
def missingFullKinds : List String :=
  let seen := (List.range 300).flatMap fun seed =>
    (procedures (generate seed (full := true))).flatMap fullKinds
  let ops := [coreOpExpr (.map .Const), coreOpExpr (.map .Select), coreOpExpr (.map .Update),
    coreOpExpr (.seq .Empty), coreOpExpr (.seq .Length), coreOpExpr (.seq .Build),
    strConcatOp].filterMap fun | .op _ o _ => some o.name | _ => none
  (["inout", "output named like an input", "output before inout", "structured", "cfg", "opaque",
    "transparent", "return", "goto", "branch", "goto a, b", "free precondition",
    "checked precondition", "free postcondition", "checked postcondition",
    "cover", "forall", "exists", "update keyed by a lookup", "assignment x := x[k := v]",
    "alias and its type",
    "reference of the input's type", "reference of the output's type"] ++ ops).filter
      (!seen.contains ·)

/-- info: [] -/
#guard_msgs in
#eval missingFullKinds

end Core.RandomProgramsTest

end
