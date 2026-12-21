/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.NameSets

/-! # The prefixes of the names of the declarations a pass added -/

public section

namespace Core

/-- The prefixes of the internal names of the declarations of `out` that `p` does not have
    (none of whose names `p` declares): their names (`Decl.names`) and, for a procedure, the
    labels of its checks (`Decl.checkLabels`) and the names of its parameters. A pass that
    records these records a prefix exactly when a declaration it added has a name with it. The
    names inside the declarations' types and expressions, such as type variables, do not count.
    The prefix of a name is its `Strata.Name.internalPrefixOf`, followed by `_` when the name
    continues with `_` and the prefix has no `@`: `$__pre_r_calls_0` gives `$__pre_`, which,
    unlike `$__pre`, a claimed prefix `$__precond_` does not overlap. -/
@[expose] def Program.addedDeclPrefixes (p out : Program) : List String :=
  let declared := Std.HashSet.ofList (p.decls.flatMap fun d => d.names.map (·.name))
  let added := out.decls.filter fun d => !d.names.any fun n => declared.contains n.name
  let names := added.flatMap fun d => d.names.map (·.name) ++ d.checkLabels ++ match d with
    | .proc q _ => (q.header.inputs.keys ++ q.header.outputs.keys).map (·.name)
    | _ => []
  (names.filter Strata.Name.isInternal |>.map fun n =>
    let pfx := Strata.Name.internalPrefixOf n
    if (n.toList.drop pfx.length).head? == some '_' && !pfx.toList.contains '@' then pfx ++ "_"
    else pfx).eraseDups

end Core

end -- public section
