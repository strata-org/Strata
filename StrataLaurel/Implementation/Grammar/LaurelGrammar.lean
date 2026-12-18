/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
-- Laurel dialect definition, loaded from LaurelGrammar.st.
-- The grammar supports:
--   * Polymorphism: `<T>` type-param binders on
--     procedure/composite/datatype/type-alias; `appliedType` (`Box<int>`, datatype
--     type parameters); `parenType` so parenthesized/applied types round-trip;
--     `new C<τ>`; `is`/`as` operands widened to LaurelType; `extends` parents as
--     LaurelType (generic parents); the `type Name = Target` alias command; and a
--     `FieldPath` category for chained-field writes.
--   * Opaque types: the `opaque Name<T…>` command, declaring a natively-implemented
--     type with type parameters but no constructors (lowered to a Core
--     `TypeDecl.con` / SMT `declare-sort`, unlike a datatype).
--   * The exceptional channel: `throw`, `try`/`catch`/`finally`, a `throws (e: T)`
--     signature clause that always binds the thrown value (there is no unbound
--     form), and repeatable `throwsOn <guard> { ensures … modifies … }` behavior-case
--     blocks inside `opaqueSpec`, beside `ensures`/`modifies`. A pass-generated
--     `modifiesWhenClause` (`modifies <refs> when <guard>`) renders the guarded
--     frames `EliminateExceptions` leaves behind; users never write it.
--   * Compound-assignment ops (`+=`, `-=`, `*=`, `/=`, `%=`, `^=`); an optional
--     `entry` clause on `procedure` (producer-set interpretation entry point);
--     `free`/`checked` modifiers on requires/ensures clauses; an optional type
--     annotation on `assignTargetDecl` (at explicit @[prec(0)], like `varDecl`, so
--     it prints without parentheses); and file-scope global declarations.
-- NOTE: Changes to LaurelGrammar.st are not automatically tracked by the build system.
-- Update this file (e.g. the token below) to trigger a recompile after modifying LaurelGrammar.st.
-- Rebuild trigger token: coroutines+exceptions merge (assignTargetDecl-prec0,
-- throwsOn-blocks).
-- Rebuild trigger token: guarded-modifies-groups
-- Rebuild trigger: file-scope global declarations.
-- Rebuild trigger: declared global reads/writes on opaqueSpec.
-- Rebuild trigger token: totalMapType rename (frees `Map` for the partial map)
-- Rebuild trigger token: clause summaries and opaque type parameters print without parentheses
-- Rebuild trigger token: heap field declarations ($heapfield, prec 0)
-- Rebuild trigger token: heap field locations ($heapfield ... as Owner.field, prec 0)
-- Rebuild trigger token: inferred throws clauses
-- Rebuild trigger token: the `check` statement (check-only assertion), wrapped
-- Rebuild trigger token: goto and block invariants
-- Rebuild trigger token: native arrays (Array<T>, new Array<T>(n), a[i]) 7
-- Rebuild trigger token: implicit procedures
-- Rebuild trigger token: frame procedures
-- Rebuild trigger token: unverified clause on procedure
public import Strata.Init
public import StrataDDM.AST
import StrataDDM.BuiltinDialects.Init
import StrataDDM.Integration.Lean.HashCommands

namespace Strata.Laurel

public section

#load_dialect "StrataLaurel/Implementation/Grammar/LaurelGrammar.st"

end
