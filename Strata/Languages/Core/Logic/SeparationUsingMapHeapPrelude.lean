/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Program
public import StrataDDM.AST
import Strata.Languages.Core.DDMTransform.Translate
import StrataDDM.Integration.Lean.HashCommands -- shake: keep
import Strata.Languages.Core.DDMTransform.Grammar

/-! # A prelude for programs that keep a heap in a map

`preludeDDM` is a Core program declaring what a program with a heap
`h : Map K (Option (Cell K T))` uses, for a type `K` of addresses and a type `T` of cell data, a
cell holding `None()` being unallocated:

- the datatypes `Cell K T` (an address of type `K` or data of type `T`) and `Option`;
- the functions `singleton(m, x)`, saying that `m` allocates exactly the cell at `x`, and
  `pointsTo(m, x, v)`, saying that `m` allocates exactly the cell at `x`, and holds `v` there;
- the procedures `MapHeap.Load(a, h, out x)` and `MapHeap.Store(a, v, inout h)`, which read
  and write an allocated cell, `MapHeap.Free(a, inout h)`, which frees one, and
  `MapHeap.Alloc(v, out a, inout h)`, which picks an unallocated cell `a` and writes `v` there,
  and requires that `h` has one (`hasFree`). An SMT solver may not find the witness of
  `hasFree` itself, even at `mapConst(None())`: a caller verified by SMT states an unallocated
  address, for example `assume h[k] == None()` or a precondition saying so.

The functions and procedures are polymorphic in `K` and `T`.

`withPrelude p` puts the prelude's types and functions before the declarations of `p`, and its
procedures before the first procedure of `p`, so that they see the functions `p` declares
before it. A program written against the
prelude declares, for its parser, the types and functions of the prelude it uses (for example
`type Cell (K : Type, T : Type);` or
`function singleton<K, T>(m : Map K (Option (Cell K T)), x : K) : bool;`); `withPrelude`
drops every declaration of `p` that declares a name the prelude declares, so the prelude's
definitions replace these.
-/

namespace Core.Logic.SeparationUsingMapHeapPrelude

public section

/-- The prelude, as a Core program in concrete syntax. -/
def preludeDDM : StrataDDM.Program :=
#strata
program Core;

datatype Cell (K : Type, T : Type) { Addr(addr: K), Data(data: T) };
datatype Option (a : Type) { None(), Some(val: a) };

// m allocates exactly the cell at x.
function singleton<K, T>(m : Map K (Option (Cell K T)), x : K) : bool {
  m[x] != None() && (forall k : K :: k != x ==> m[k] == None())
}

// m allocates exactly the cell at x, which holds v.
function pointsTo<K, T>(m : Map K (Option (Cell K T)), x : K, v : Option (Cell K T)) : bool {
  v != None() && m[x] == v && (forall k : K :: k != x ==> m[k] == None())
}

procedure MapHeap.Load<K, T>(a : K, h : Map K (Option (Cell K T)), out x : Option (Cell K T))
spec {
  requires [allocated]: h[a] != None();
  ensures [read]: x == h[a];
}
{
  x := h[a];
};

procedure MapHeap.Store<K, T>(a : K, v : Option (Cell K T),
    inout h : Map K (Option (Cell K T)))
spec {
  requires [allocated]: h[a] != None();
  ensures [written]: h == old(h)[a := v];
}
{
  h := h[a := v];
};

procedure MapHeap.Free<K, T>(a : K, inout h : Map K (Option (Cell K T)))
spec {
  requires [allocated]: h[a] != None();
  ensures [freed]: h == old(h)[a := None()];
}
{
  h := h[a := None()];
};

procedure MapHeap.Alloc<K, T>(v : Option (Cell K T), out a : K,
    inout h : Map K (Option (Cell K T)))
spec {
  requires [nonempty]: v != None();
  requires [hasFree]: exists k : K :: h[k] == None();
  ensures [fresh]: old(h)[a] == None();
  ensures [written]: h == old(h)[a := v];
}
{
  havoc a;
  assume [unallocated]: h[a] == None();
  h := h[a := v];
};
#end

/-- The prelude, as a Core program. -/
def prelude : Program :=
  (Strata.TransM.run Inhabited.default (Strata.translateProgram preludeDDM)).fst

/-- The names the prelude declares: its types, functions and procedures, and the
    constructors, testers and destructors of its datatypes. -/
def preludeNames : List Expression.Ident :=
  prelude.decls.flatMap fun d => d.names ++ d.funcNames

/-- Whether `d` declares a procedure. -/
def isProcDecl (d : Decl) : Bool :=
  match d with
  | .proc _ _ => true
  | _ => false

/-- `p` with the prelude, without its declarations of names the prelude declares: the
    prelude's types and functions, then `p`'s declarations up to its first procedure, then the
    prelude's procedures, then the rest of `p`. The prelude's procedures thus see the types and
    functions `p` declares before its first procedure, as that procedure does. -/
def withPrelude (p : Program) : Program :=
  let own := p.decls.filter fun d => !(d.names ++ d.funcNames).any (· ∈ preludeNames)
  let (before, after) := own.span fun d => !isProcDecl d
  { decls := prelude.decls.filter (fun d => !isProcDecl d) ++ before ++
      prelude.decls.filter isProcDecl ++ after }

end -- public section

end Core.Logic.SeparationUsingMapHeapPrelude
