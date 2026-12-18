/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Program
public import Strata.Languages.Core.Statement

/-! # The obligations of a statement list and of a program

The `assert`/`cover` ids (label and metadata) of a statement list, at any depth, of a CFG's
blocks, and of a program's structured procedure bodies, in program order.  The back-links of the
phases that keep labels find the statement an obligation id stands for among them (`sameId`),
exactly or up to a key (`uniqueUpTo`).

Key definitions: `stmtsObls`, `cfgObls`, `programObls`, `sameId`, `uniqueUpTo`. -/

namespace Core
namespace ObligationIds

open Imperative

public section

/-- Does `i` identify the same `assert`/`check`/`cover` as `a`: the same label and metadata? -/
@[expose] def sameId (a i : AssertId Expression) : Bool :=
  i.label == a.label && decide (i.md = a.md)

mutual
/-- The `assert`/`check`/`cover` ids of a statement list, in order. -/
@[expose] def stmtsObls : Statements → List (AssertId Expression)
  | [] => []
  | s :: rest => stmtObls s ++ stmtsObls rest
/-- The `assert`/`check`/`cover` ids of a statement, in order. -/
@[expose] def stmtObls : Statement → List (AssertId Expression)
  | .cmd (.cmd (.assert l _ md)) | .cmd (.cmd (.check l _ md)) | .cmd (.cmd (.cover l _ md)) =>
    [{ label := l, md := md }]
  | .block _ ss _ => stmtsObls ss
  | .ite _ tss ess _ => stmtsObls tss ++ stmtsObls ess
  | .loop _ _ _ body _ => stmtsObls body
  | .cmd (.cmd (.assume ..)) | .cmd (.cmd (.init ..)) | .cmd (.cmd (.set ..)) | .cmd (.call ..)
  | .exit .. => []
end

/-- The `assert`/`check`/`cover` ids of the blocks of `g`, in block order. -/
@[expose] def cfgObls (g : DetCFG) : List (AssertId Expression) :=
  g.blocks.flatMap fun (_, b) => b.cmds.filterMap fun
    | .cmd (.assert l _ md) | .cmd (.check l _ md) | .cmd (.cover l _ md) =>
      some { label := l, md := md }
    | .cmd (.assume ..) | .cmd (.init ..) | .cmd (.set ..) | .call .. => none

/-- **The id of `ids` that `a` stands for, up to `key`**: the one id of `ids` whose image under
    `key` is that of `a` (`sameId`), and `none` when no id or more than one has it. -/
@[expose] def uniqueUpTo (key : AssertId Expression → AssertId Expression)
    (ids : List (AssertId Expression)) (a : AssertId Expression) : Option (AssertId Expression) :=
  let k := key a
  match ids.filter (fun i => sameId k (key i)) with
  | [w] => some w
  | _ => none

/-- The `assert`/`cover` ids of a program's structured procedure bodies, in order. -/
@[expose] def programObls (p : Program) : List (AssertId Expression) :=
  p.decls.flatMap fun d =>
    match d with
    | .proc proc _ =>
      match proc.body with
      | .structured ss _ => stmtsObls ss
      | .cfg _ _ | .abstract => []
    | _ => []

end -- public section

end ObligationIds
end Core
