/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness

/-! # Phases keep the functions generated for the datatypes named apart

`DatatypeFnsApart s p` says that the functions generated for the datatypes of `p` have distinct
names, none of them a name of the state's factory. A phase keeps it when the functions generated
for its output's datatypes are among its input's, in order, and its output state's factory has
no name that its input state's factory lacks among them. Every phase from type checking to
monomorphization keeps the datatype declarations of the program and either keeps the state's
factory or keeps its names.

Key theorems: `DatatypeFnsApart.of_sublist`, `DatatypeFnsApart.of_decls`. -/

namespace Core.Specification.Analysis.WPPipeline

open Core Lambda

public section

/-- **`DatatypeFnsApart` carries to a state and a program whose datatypes generate a sublist of
    the functions** and whose state's factory finds no name the first state's factory does not
    find. -/
theorem DatatypeFnsApart.of_sublist {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : DatatypeFnsApart s p) (hd : (p'.decls.flatMap dtFns).Sublist (p.decls.flatMap dtFns))
    (hf : ∀ n : String, s.factory[n]? = none → s'.factory[n]? = none) :
    DatatypeFnsApart s' p' :=
  ⟨h.1.sublist (hd.map _), fun g hg => hf _ (h.2 g (hd.subset hg))⟩

/-- **`DatatypeFnsApart` carries to a program whose datatypes generate the same functions**, in a
    state whose factory finds no name the first state's factory does not find. -/
theorem DatatypeFnsApart.of_decls {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : DatatypeFnsApart s p) (hd : p'.decls.flatMap dtFns = p.decls.flatMap dtFns)
    (hf : ∀ n : String, s.factory[n]? = none → s'.factory[n]? = none) :
    DatatypeFnsApart s' p' :=
  DatatypeFnsApart.of_sublist h (hd ▸ List.Sublist.refl _) hf

/-- **`DatatypeFnsApart` carries to a state with the same factory and a program whose datatypes
    generate the same functions.** -/
theorem DatatypeFnsApart.of_decls_eq {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : DatatypeFnsApart s p) (hd : p'.decls.flatMap dtFns = p.decls.flatMap dtFns)
    (hF : s'.factory = s.factory) : DatatypeFnsApart s' p' :=
  DatatypeFnsApart.of_decls h hd fun _ hn => hF ▸ hn

/-- Mapping the declarations by a function that keeps the functions each declaration generates
    for its datatypes keeps those of the list. -/
theorem flatMap_dtFns_map {f : Decl → Decl} (hf : ∀ d, dtFns (f d) = dtFns d) (ds : List Decl) :
    (ds.map f).flatMap dtFns = ds.flatMap dtFns := by
  simp only [List.flatMap_map, hf]

/-- The functions the declarations generate for their datatypes are those generated for their
    datatype blocks. -/
private theorem flatMap_dtFns_eq_blocks (ds : List Decl) :
    ds.flatMap dtFns = (TermCheckFacts.dataBlocks ds).flatMap fun b =>
      match Lambda.genBlockFactory (T := CoreLParams) b with
      | .ok fs => fs.toArray.toList
      | .error _ => [] := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rcases d with ⟨_ | _ | b, md⟩ | _ | _ | _ | _ | _ | _ <;>
      simp only [List.flatMap_cons, dtFns, TermCheckFacts.dataBlocks, List.filterMap_cons, ih,
        List.nil_append] <;> rfl

/-- Declaration lists with the same datatype blocks generate the same functions for them. -/
theorem flatMap_dtFns_of_dataBlocks {ds ds' : List Decl}
    (h : TermCheckFacts.dataBlocks ds' = TermCheckFacts.dataBlocks ds) :
    ds'.flatMap dtFns = ds.flatMap dtFns := by
  rw [flatMap_dtFns_eq_blocks, h, ← flatMap_dtFns_eq_blocks]

end -- public section

end Core.Specification.Analysis.WPPipeline
