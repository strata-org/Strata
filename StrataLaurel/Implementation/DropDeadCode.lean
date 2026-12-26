/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataLaurel.Implementation.LaurelAST
public import StrataLaurel.Implementation.LaurelPass
import StrataLaurel.Implementation.MapStmtExpr
import StrataLaurel.Implementation.LabelledJumps

/-!
# Drop Dead Code

Drops the labelled blocks that no jump reaches, and then the declarations of
`Unknown`-typed locals that nothing mentions.

`EliminateExceptions` drops a catch clause that can never fire. The blocks only that
clause jumped to are then unreachable, and the locals typed after its binding have no
type Core can translate. A labelled block is dropped when it follows a statement that
ends abruptly and no jump names its label or a label nested in it.
-/

namespace Strata.Laurel

/-- The labels some jump in `e` names. -/
private def jumpLabels (e : StmtExprMd) : Std.HashSet String :=
  (collectStmtExprList (fun n => match n.val with
    | .Goto l _ => [l]
    | _ => []) e).foldl (·.insert ·) {}

/-- `stmts` without the labelled blocks that follow a statement ending abruptly and
    of whose labels, their own and those nested in them, no jump names one: nothing
    can reach them. -/
private partial def dropDeadBlocks (exited targets : Std.HashSet String) : List StmtExprMd → List StmtExprMd
  | [] => []
  | s :: rest =>
    let rest := if endsAbruptlyIn exited s then
        rest.dropWhile fun t => match t.val with
          | .Block _ (some _) _ _ => !((statementLabels t).any targets.contains)
          | _ => false
      else rest
    s :: dropDeadBlocks exited targets rest

private def labelledBlockCount (e : StmtExprMd) : Nat :=
  (collectStmtExprList (fun n => match n.val with
    | .Block _ (some _) _ _ => [()]
    | _ => []) e).length

/-- The locals `e` reads or assigns. -/
private def mentionedLocals (e : StmtExprMd) : Std.HashSet String :=
  (collectStmtExprList (fun n => match n.val with
    | .Var (.Local x) => [x.text]
    | .Assign targets _ => targets.filterMap fun t => match t.val with
      | .Local x => some x.text
      | _ => none
    | _ => []) e).foldl (·.insert ·) {}

public section

/-- Drop the code no jump reaches any more and then the declarations of `Unknown`-typed
    locals that nothing mentions. -/
partial def dropDeadCode (body : StmtExprMd) : StmtExprMd :=
  let targets := jumpLabels body
  let exited := exitedLabels body
  let body' := mapStmtExpr (fun n => match n.val with
    | .Block ss l invs dec => ⟨.Block (dropDeadBlocks exited targets ss) l invs dec, n.source⟩
    | _ => n) body
  if labelledBlockCount body' < labelledBlockCount body then dropDeadCode body' else
  let used := mentionedLocals body'
  mapStmtExpr (fun n => match n.val with
    | .Block ss l invs dec => ⟨.Block (ss.filter fun s => match s.val with
        | .Var (.Declare ⟨x, some ⟨.Unknown, _⟩⟩) => used.contains x.text
        | _ => true) l invs dec, n.source⟩
    | _ => n) body'

/-- Pipeline pass: drop the labelled blocks no jump reaches and the unused
    `Unknown`-typed locals. -/
public def dropDeadCodePass : LaurelPass where
  name := "DropDeadCode"
  documentation := "Drops the labelled blocks no jump reaches and the declarations of `Unknown`-typed locals left unused. `EliminateExceptions` drops a catch clause that can never fire, which leaves the blocks only that clause jumped to unreachable and the locals typed after its binding without a type Core can translate."
  run := fun _ p _m => (Id.run (mapProgramProceduresM (mapProcedureBodiesM (m := Id) (pure ∘ dropDeadCode)) p), [], {})

end -- public section
end Strata.Laurel
