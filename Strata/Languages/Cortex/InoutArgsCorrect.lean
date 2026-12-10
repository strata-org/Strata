/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.InoutArgsSimRun
public import Strata.Languages.Cortex.HeapExplicitProps
public import Strata.Languages.Cortex.CopyAssignedInputsCorrect
public import Strata.Transform.Specification
import all Strata.Languages.Cortex.InoutArgs
import all Strata.Languages.Cortex.InoutArgsProps
import all Strata.Languages.Cortex.InoutArgsSim
import all Strata.Languages.Cortex.InoutArgsSimRun
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.TypedRunProps
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.HeapExplicit
import all Strata.Languages.Cortex.HeapExplicitProps
import all Strata.Languages.Cortex.CopyAssignedInputsCorrect
import Strata.Languages.Cortex.HeapExplicitCallsMain
import Strata.Languages.Cortex.HeapProps
import Strata.Languages.Cortex.TrivialPassesCorrect
import all Strata.Languages.Cortex.PruneUnreachableCorrect
import all Init.Data.String.TakeDrop
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import Strata.Languages.Core.Logic.LangDefProps
import Strata.Languages.Cortex.LangDefProps

/-! # Correctness of `InoutArgs`

`InoutArgs.run` passes each in-out argument of a call that is not the call's target there through
a fresh temporary with the prefix `$inoutArg`: the temporary takes the argument before the call,
the call passes it in place, and the target takes the temporary after the call. The temporaries
are declared at the body's entry. The pass runs right after `LowerCTE` on every route.

`inoutArgs_overapproximates` is that every run of the input from an entry has a run of the
output from the entry with the lowered body (`lowerFrame`), from the same initial environment,
event by event up to the stores the conditions are captured in (`HeapExplicit.heapTraceRel`, with
no event inserted), to a final store that agrees with the input's on every name the input's binds
(`EnvStoreAgree`).

## Key definitions

- `tempNamesFree`, `inoutTypesAgree`, `globalsNil`, `handlersNil`,
  `paramsUnconstrained`, `InoutPre`: the static premises.
- `lowerFrame`, `FramePre`, `InoutRin`: the entries and the initial environments.

## Key theorems

- `inoutArgs_overapproximates`.
-/

namespace Cortex.InoutArgs

open Imperative Lambda Strata.Logic Imperative.Specification.Transform Cortex.Sem

public section

/-! ## The premises -/

/-- No name of `Γ` has the prefix of the temporaries: no parameter, no variable a body uses or
declares, no handler binder, no free variable of a precondition, a postcondition, a constraint or
a witness of a constrained type, and no global. -/
def tempNamesFree (Γ : UnorderedProgram) : Bool :=
  (Γ.procedures.flatMap HeapExplicit.procVarNames ++ HeapExplicit.constraintVarNames Γ ++
    HeapExplicit.witnessVarNames Γ ++ Γ.globals.map (·.1.name)).all fun n => !tempPfx.isPrefixOf n

/-- Every procedure named like the unwrap of a nullable reference (`nullableValueName`) has no
in-out position, so that the pass keeps the arguments of its calls in place. -/
def unwrapNoInout (Γ : UnorderedProgram) : Bool :=
  Γ.procedures.all fun q => q.name != nullableValueName || (inoutPositions q).isEmpty

/-- An in-out input and its output have one erased type. -/
def inoutTypesAgree (Γ : UnorderedProgram) : Bool :=
  Γ.procedures.all fun p => (inoutPositions p).all fun (i, j) =>
    match p.inputs[i]?, p.outputs[j]? with
    | some xi, some xo => decide (eraseTy (Program.unordered Γ).ctx xi.2 =
        eraseTy (Program.unordered Γ).ctx xo.2)
    | _, _ => true

/-- `Γ` has no globals. -/
def globalsNil (Γ : UnorderedProgram) : Bool := Γ.globals.isEmpty

/-- No body of a procedure of `Γ` has handlers. -/
def handlersNil (Γ : UnorderedProgram) : Bool :=
  Γ.procedures.all fun p => p.body.all (·.handlers.isEmpty)

/-- No parameter and no `init` of a procedure of `Γ` has a constrained type. -/
def paramsUnconstrained (Γ : UnorderedProgram) : Bool :=
  Γ.procedures.all fun p =>
    (p.inputs ++ p.outputs).all
        (fun xt => (constrainedName? (Program.unordered Γ).ctx xt.2).isNone) &&
    p.body.all fun b => b.cfg.blocks.all fun (_, blk) => blk.cmds.all fun
      | .cmd (.init _ t _ _) => (constrainedName? (Program.unordered Γ).ctx t).isNone
      | _ => true

/-- The static premises of `inoutArgs_overapproximates`, each of which holds at the pass's
position, right after `LowerCTE`:
- `typed`: the typed-run invariant's check (`ProgTyped`), as the type checker leaves the program;
- `inout`: an in-out input and its output have one erased type (`inoutTypesAgree`);
- `names`: no name has the prefix of the temporaries, which no front end produces
  (`tempNamesFree`);
- `globals`: no globals, after `LowerGlobals` (`globalsNil`);
- `handlers`: no handlers, after `LowerExceptions` (`handlersNil`);
- `unconstrained`: no parameter and no `init` of a constrained type, after `LowerCTE`, so that no
  constraint check is put around a call or a write (`paramsUnconstrained`);
- `unwrap`: the unwrap of a nullable reference has no in-out position, which the early checks
  refuse (`unwrapNoInout`). -/
structure InoutPre (Γ : UnorderedProgram) : Prop where
  typed : ProgTyped (Program.unordered Γ).ctx = true
  inout : inoutTypesAgree Γ = true
  names : tempNamesFree Γ = true
  globals : globalsNil Γ = true
  handlers : handlersNil Γ = true
  unconstrained : paramsUnconstrained Γ = true
  unwrap : unwrapNoInout Γ = true

/-- An entry with the body of its frame lowered as the pass lowers it, with the names of its
parameters, those its body assigns, and the globals as the names the temporaries avoid. -/
@[expose] def lowerFrame (Γ : UnorderedProgram) (st : Entry) : Option Entry :=
  some { st with frame := { st.frame with body := (lowerBody Γ (Γ.globals.map (·.1.name) ++
    (st.frame.inputs ++ st.frame.outputs).map (·.name) ++ st.frame.body.assignedNames)
      st.frame.body) } }

/-- The entries of `inoutArgs_overapproximates`: the frame of the procedure of `Γ` it names,
whose body has a block at its entry label, with postconditions that read no temporary and not
`$callThrown`. -/
@[expose] def FramePre (Γ : UnorderedProgram) (st : Entry) : Prop :=
  (∃ p, Γ.findProcedure? st.frame.proc = some p ∧ p.body = some st.frame.body ∧
    p.inputs.map Prod.fst = st.frame.inputs ∧ p.outputs.map Prod.fst = st.frame.outputs) ∧
  (∀ post ∈ st.ensures, ∀ x ∈ HasFvars.getFvars (P := Core.Expression) post.cond,
    IsTemp x = false ∧ x.name ≠ LowerExceptions.callThrown) ∧
  (st.frame.body.cfg.blocks.lookup st.frame.body.cfg.entry).isSome = true

/-- The initial environments are equal, the store holds only safe references in the heap it
starts from, except for `$entryHeap` itself (`CopyAssignedInputs.copyRin`), that heap is closed,
and every ground type has a value safe in every heap (`SafeValues`), which the declarations of
the temporaries take. -/
@[expose] def InoutRin (Γ : UnorderedProgram) (ρ ρ' : Imperative.Env Core.Expression) : Prop :=
  CopyAssignedInputs.copyRin ρ ρ' ∧
    HeapClosed (Program.unordered Γ).ctx ρ.factory (entryHeap ρ.factory ρ.store) ∧
    SafeValues ρ.factory

/-- The facts the simulation reads hold for an input of the premises. -/
theorem InoutPre.simCtx {Γ : UnorderedProgram} (h : InoutPre Γ) :
    SimCtx Γ where
  glob := List.isEmpty_iff.1 h.globals
  typed := h.typed
  handlers p hp b hb := by
    have h1 := List.all_eq_true.1 h.handlers p hp
    rw [hb] at h1
    simpa using h1
  params p hp xt hxt := by
    have h1 := List.all_eq_true.1 h.unconstrained p hp
    simp only [Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none] at h1
    exact h1.1 xt hxt
  inits p hp b hb lb hlb x t e md hm := by
    have h1 := List.all_eq_true.1 h.unconstrained p hp
    simp only [Bool.and_eq_true, List.all_eq_true, hb, Option.all_some] at h1
    have h2 := h1.2 lb hlb _ hm
    simpa using h2
  inout p hp i j hij xi xo hi ho := by
    have h1 := List.all_eq_true.1 (List.all_eq_true.1 h.inout p hp) (i, j) hij
    simp only [hi, ho, decide_eq_true_eq] at h1
    exact h1
  names n hn := by
    have h1 := List.all_eq_true.1 h.names n (List.mem_append_left _ (List.mem_append_left _ hn))
    simpa using h1
  witness n hn := by
    have h1 := List.all_eq_true.1 h.names n (List.mem_append_left _ (List.mem_append_right _ hn))
    simpa using h1
  unwrap p hp := by
    have h1 := List.all_eq_true.1 h.unwrap p
      (List.mem_of_find?_eq_some hp)
    have hn : p.name = nullableValueName := by
      simpa using List.find?_some hp
    simpa [hn] using h1

/-! ## The variables of a lowered body -/

section Vars

variable {Γ : UnorderedProgram}

/-- The variables of `c'` are those of `c` or temporaries named in `T`: its expressions' free
variables, the variables it updates, and those it declares, which are `c`'s. -/
private def VarsIn (c' c : IRCmd) (T : List String) : Prop :=
  (∀ e ∈ c'.exprs, ∀ x ∈ HasFvars.getFvars (P := Core.Expression) e,
    (∃ e₀ ∈ c.exprs, x ∈ HasFvars.getFvars (P := Core.Expression) e₀) ∨ x.name ∈ T) ∧
  (∀ x ∈ c'.updated, x ∈ c.updated ∨ x.name ∈ T) ∧ ∀ x ∈ c'.declared, x ∈ c.declared

/-- An argument of a group's call is an argument of the call or a temporary of the group. -/
private theorem mem_groupArgs {args : List Expr} {pts : List Pt} {e : Expr}
    (he : e ∈ groupArgs args pts) : e ∈ args ∨ ∃ pt ∈ pts, e = mkFvar pt.2 := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 he
  rcases groupArgs_getElem? args pts n with ⟨pt, hpt, -, hge⟩ | ⟨-, hge⟩ <;> rw [hge] at hn
  · obtain ⟨-, -, rfl⟩ := Option.map_eq_some_iff.1 hn; exact .inr ⟨pt, hpt, rfl⟩
  · exact .inl (List.mem_of_getElem? hn)

/-- A command of the group of a call has the call's variables or the group's temporaries. -/
private theorem group_vars {p : Procedure} {lhs : List Core.Expression.Ident} {q : ProcName}
    {args : List Expr} {md : MD} {temps : List String} {c' : IRCmd}
    (h : c' ∈ groupCmds ((tempPositions p lhs args).zip temps) lhs q args md) :
    VarsIn c' (.call lhs q args md) temps := by
  have hpt : ∀ pt ∈ (tempPositions p lhs args).zip temps, pt.1.2.2.1 ∈ args ∧
      pt.1.2.2.2.1 ∈ lhs ∧ pt.2 ∈ temps := fun pt hpt => by
    obtain ⟨-, ha, hx, -⟩ := mem_tempPositions (List.of_mem_zip hpt).1
    exact ⟨List.mem_of_getElem? ha, List.mem_of_getElem? hx, (List.of_mem_zip hpt).2⟩
  have hfv : ∀ (t : String) (x : Core.Expression.Ident),
      x ∈ HasFvars.getFvars (P := Core.Expression) (mkFvar t) → x.name = t := fun t x hx => by
    rw [getFvars_mkFvar, List.mem_singleton] at hx; rw [hx]; rfl
  simp only [groupCmds, groupPre, groupPost, copyBack, List.mem_append, List.mem_map,
    List.mem_singleton] at h
  rcases h with (⟨pt, hm, rfl⟩ | rfl) | ⟨pt, hm, rfl⟩
  · obtain ⟨ha, -, ht⟩ := hpt pt hm
    refine ⟨fun e he x hx => .inl ⟨e, ?_, hx⟩, fun x hx => .inr ?_, nofun⟩
    · simp only [IRCmd.exprs, List.mem_singleton] at he; subst he; exact ha
    · simp only [IRCmd.updated, List.mem_singleton] at hx; subst hx; exact ht
  · refine ⟨fun e he x hx => ?_, fun x hx => ?_, nofun⟩
    · rcases mem_groupArgs he with he | ⟨pt, hm, rfl⟩
      · exact .inl ⟨e, he, hx⟩
      · exact .inr (hfv _ x hx ▸ (hpt pt hm).2.2)
    · rcases mem_groupLhs hx with hx | ⟨pt, hm, rfl⟩
      · exact .inl hx
      · exact .inr (hpt pt hm).2.2
  · obtain ⟨-, hx, ht⟩ := hpt pt hm
    refine ⟨fun e he x hx' => .inr ?_, fun x hx' => .inl ?_, nofun⟩
    · simp only [IRCmd.exprs, List.mem_singleton] at he; subst he; exact hfv _ x hx' ▸ ht
    · simp only [IRCmd.updated, List.mem_singleton] at hx'; subst hx'; exact hx

/-- A lowered command has the variables of a command it lowers or temporaries it declares. -/
private theorem lowerCmds_vars :
    ∀ (u : List String) (cs : List IRCmd), ∀ c' ∈ (lowerCmds Γ u cs).2.1, ∃ c ∈ cs,
      VarsIn c' c ((lowerCmds Γ u cs).1.map declName)
  | u, [], c', h => by simp [lowerCmds] at h
  | u, c :: cs, c', h => by
    have hl : lowerCmds Γ u (c :: cs) = ((lowerCmd Γ u c).1 ++
        (lowerCmds Γ (lowerCmd Γ u c).2.2 cs).1, (lowerCmd Γ u c).2.1 ++
        (lowerCmds Γ (lowerCmd Γ u c).2.2 cs).2.1, (lowerCmds Γ (lowerCmd Γ u c).2.2 cs).2.2) := rfl
    rw [hl] at h ⊢
    have hmono : ∀ {c₁ c₀ : IRCmd} {T T' : List String}, (∀ n ∈ T, n ∈ T') → VarsIn c₁ c₀ T →
        VarsIn c₁ c₀ T' := fun hT ⟨h1, h2, h3⟩ =>
      ⟨fun e he x hx => (h1 e he x hx).imp_right (hT _), fun x hx => (h2 x hx).imp_right (hT _), h3⟩
    rcases List.mem_append.1 h with h | h
    · rcases lowerCmd_cases (Γ := Γ) (u := u) (c := c) with he |
        ⟨lhs, q, args, md, p, rfl, -, -, he⟩
      · rw [he] at h
        obtain rfl := List.mem_singleton.1 h
        exact ⟨c', .head _, fun e he x hx => .inl ⟨e, he, hx⟩, fun x hx => .inl hx, fun x hx => hx⟩
      · rw [he] at h
        refine ⟨_, .head _, hmono (fun n hn => ?_) (group_vars h)⟩
        rw [List.map_append, he]
        exact List.mem_append_left _ (by rw [groupDecls_names]; exact hn)
    · obtain ⟨c₀, hc₀, hv⟩ := lowerCmds_vars _ cs c' h
      exact ⟨c₀, .tail _ hc₀, hmono (fun n hn => by
        rw [List.map_append]; exact List.mem_append_right _ hn) hv⟩

/-- A pair found by a lookup is in the list. -/
private theorem mem_of_lookup' {β : Type _} {l : List (Label × β)} {t : Label} {v : β}
    (h : l.lookup t = some v) : (t, v) ∈ l := by
  obtain ⟨l₁, l₂, he, -⟩ := List.lookup_eq_some_iff.1 h
  simp [he]

/-- The blocks of a lowered body hold the commands of the lowered blocks, and the declarations of
the temporaries when the body has a block at its entry. -/
private theorem sub_lowerBody {u : List String} {b : Body} :
    (∀ lb' ∈ (lowerBlocks Γ u b.cfg.blocks).2, ∃ lb'' ∈ (lowerBody Γ u b).cfg.blocks,
      ∀ c ∈ lb'.2.cmds, c ∈ lb''.2.cmds) ∧
    ((b.cfg.blocks.lookup b.cfg.entry).isSome = true →
      ∀ c ∈ (lowerBlocks Γ u b.cfg.blocks).1, ∃ lb'' ∈ (lowerBody Γ u b).cfg.blocks,
        c ∈ lb''.2.cmds) := by
  rw [lowerBody_eq]
  split
  · rename_i he
    exact ⟨fun lb' h => ⟨lb', h, fun _ h => h⟩, fun _ c hc => by
      rw [List.isEmpty_iff.1 he] at hc; cases hc⟩
  · unfold withDecls
    dsimp only
    split
    · exact ⟨fun lb' h => ⟨lb', .tail _ h, fun _ h => h⟩, fun _ c hc => ⟨_, .head _, hc⟩⟩
    · refine ⟨fun lb' h => ⟨_, List.mem_map_of_mem h, fun c hc => ?_⟩, fun hent c hc => ?_⟩
      · obtain ⟨l, blk⟩ := lb'
        dsimp only
        split
        · exact List.mem_append_right _ hc
        · exact hc
      · obtain ⟨blk, hl⟩ := Option.isSome_iff_exists.1 hent
        obtain ⟨u₀, hl', -⟩ := lowerBlocks_lookup Γ u b.cfg.blocks _ blk hl
        refine ⟨_, List.mem_map_of_mem (mem_of_lookup' hl'), ?_⟩
        have hent' : (b.cfg.entry == (loweredBlocks Γ u b).cfg.entry) = true := by
          simp [loweredBlocks]
        simp only [hent', ↓reduceIte]
        exact List.mem_append_left _ hc

/-- A block of the body is lowered to a block of the lowered blocks. -/
private theorem lowerBlocks_mem :
    ∀ (u : List String) (bs : List (Label × LBlock)), ∀ lb ∈ bs, ∃ u₀,
      (lb.1, { lb.2 with cmds := (lowerCmds Γ u₀ lb.2.cmds).2.1 }) ∈ (lowerBlocks Γ u bs).2
  | _, [], _, h => nomatch h
  | u, (l, blk) :: bs, lb, h => by
    have h2 : (lowerBlocks Γ u ((l, blk) :: bs)).2 =
        (l, { blk with cmds := (lowerCmds Γ u blk.cmds).2.1 }) ::
          (lowerBlocks Γ (lowerCmds Γ u blk.cmds).2.2 bs).2 := rfl
    rw [h2]
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨u, .head _⟩
    · obtain ⟨u₀, hm⟩ := lowerBlocks_mem _ bs lb h
      exact ⟨u₀, .tail _ hm⟩

/-- A command that is no call is kept by the lowering. -/
private theorem mem_lowerCmds_of {c : IRCmd} (hc : ∀ lhs q args md, c ≠ .call lhs q args md) :
    ∀ (u : List String) (cs : List IRCmd), c ∈ cs → c ∈ (lowerCmds Γ u cs).2.1
  | _, [], h => nomatch h
  | u, c₀ :: cs, h => by
    have hl : (lowerCmds Γ u (c₀ :: cs)).2.1 = (lowerCmd Γ u c₀).2.1 ++
        (lowerCmds Γ (lowerCmd Γ u c₀).2.2 cs).2.1 := rfl
    rw [hl]
    rcases List.mem_cons.1 h with rfl | h
    · rcases lowerCmd_cases (Γ := Γ) (u := u) (c := c) with he | ⟨lhs, q, args, md, -, rfl, -⟩
      · rw [he]; exact List.mem_append_left _ (.head _)
      · exact absurd rfl (hc lhs q args md)
    · exact List.mem_append_right _ (mem_lowerCmds_of hc _ cs h)

/-- **The variables of a lowered body.** A variable the lowered body uses or declares is one the
body uses or declares, or a temporary it declares; the lowered body declares the body's
variables, and, when the body has a block at its entry, the temporaries. -/
private theorem lowerBody_vars {u : List String} {b : Body}
    (hent : (b.cfg.blocks.lookup b.cfg.entry).isSome = true) :
    (∀ x ∈ (lowerBody Γ u b).used, x ∈ b.used ∨
      x.name ∈ (lowerBlocks Γ u b.cfg.blocks).1.map declName) ∧
    (∀ x ∈ (lowerBody Γ u b).declared, x ∈ b.declared ∨
      x.name ∈ (lowerBlocks Γ u b.cfg.blocks).1.map declName) ∧
    (∀ x ∈ b.declared, x ∈ (lowerBody Γ u b).declared) ∧
    ∀ n ∈ (lowerBlocks Γ u b.cfg.blocks).1.map declName, ident n ∈ (lowerBody Γ u b).declared := by
  obtain ⟨-, -, hdD⟩ := lowerBlocks_names Γ u b.cfg.blocks
  have hDinit : ∀ c ∈ (lowerBlocks Γ u b.cfg.blocks).1, ∃ t ty,
      c = .cmd (.init (ident t) ty .nondet .empty) := fun c hc => by
    obtain ⟨_, _, h⟩ := hdD c hc
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ty, t, _, _, he⟩ := tempDecl_ty h
    exact ⟨t, ty, he⟩
  -- the variables of a block of the lowered blocks
  have hB : ∀ lb' ∈ (lowerBlocks Γ u b.cfg.blocks).2, ∃ lb ∈ b.cfg.blocks,
      lb'.2.transfer = lb.2.transfer ∧ ∀ c' ∈ lb'.2.cmds, ∃ c ∈ lb.2.cmds,
        VarsIn c' c ((lowerBlocks Γ u b.cfg.blocks).1.map declName) := by
    intro lb' hlb'
    obtain ⟨lb, hlb, u₀, rfl, hd⟩ := mem_lowerBlocks Γ u b.cfg.blocks lb' hlb'
    refine ⟨lb, hlb, rfl, fun c' hc' => ?_⟩
    obtain ⟨c, hc, h1, h2, h3⟩ := lowerCmds_vars u₀ lb.2.cmds c' hc'
    have hT : ∀ n ∈ (lowerCmds Γ u₀ lb.2.cmds).1.map declName,
        n ∈ (lowerBlocks Γ u b.cfg.blocks).1.map declName := fun n hn => by
      obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hn
      exact List.mem_map_of_mem (hd d hd')
    exact ⟨c, hc, fun e he x hx => (h1 e he x hx).imp_right (hT _),
      fun x hx => (h2 x hx).imp_right (hT _), h3⟩
  -- a declaration of a temporary has no expression and updates nothing
  have hDv : ∀ c ∈ (lowerBlocks Γ u b.cfg.blocks).1, c.exprs = [] ∧ c.updated = [] ∧
      ∀ x ∈ c.declared, x.name ∈ (lowerBlocks Γ u b.cfg.blocks).1.map declName := fun c hc => by
    obtain ⟨t, ty, rfl⟩ := hDinit c hc
    refine ⟨rfl, rfl, fun x hx => ?_⟩
    simp only [IRCmd.declared, List.mem_singleton] at hx
    subst hx
    exact List.mem_map_of_mem (f := declName) hc
  -- the variables of a block of the lowered body
  have hL : ∀ lb' ∈ (lowerBody Γ u b).cfg.blocks, ∀ c' ∈ lb'.2.cmds,
      c' ∈ (lowerBlocks Γ u b.cfg.blocks).1 ∨ ∃ lb ∈ b.cfg.blocks, ∃ c ∈ lb.2.cmds,
        VarsIn c' c ((lowerBlocks Γ u b.cfg.blocks).1.map declName) := by
    intro lb' hlb' c' hc'
    rcases mem_lowerBody hlb' with h | h | ⟨blk, hblk, h⟩
    · obtain ⟨lb, hlb, -, hv⟩ := hB lb' h
      exact .inr ⟨lb, hlb, hv c' hc'⟩
    · rw [h] at hc'; exact .inl hc'
    · rw [h] at hc'
      rcases List.mem_append.1 hc' with hc' | hc'
      · exact .inl hc'
      · obtain ⟨lb, hlb, -, hv⟩ := hB _ hblk
        exact .inr ⟨lb, hlb, hv c' hc'⟩
  have hT : ∀ lb' ∈ (lowerBody Γ u b).cfg.blocks, lb'.2.transfer = .goto b.cfg.entry ∨
      ∃ lb ∈ b.cfg.blocks, lb'.2.transfer = lb.2.transfer := by
    intro lb' hlb'
    rcases mem_lowerBody hlb' with h | h | ⟨blk, hblk, h⟩
    · obtain ⟨lb, hlb, ht, -⟩ := hB lb' h; exact .inr ⟨lb, hlb, ht⟩
    · rw [h]; exact .inl rfl
    · rw [h]
      obtain ⟨lb, hlb, ht, -⟩ := hB _ hblk
      exact .inr ⟨lb, hlb, ht⟩
  obtain ⟨hsub, hsubD⟩ := sub_lowerBody (Γ := Γ) (u := u) (b := b)
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun n hn => ?_⟩
  · simp only [Body.used, List.mem_flatMap, List.mem_append] at hx
    obtain ⟨lb', hlb', hx⟩ := hx
    rcases hx with ⟨c', hc', hx⟩ | hx
    · rcases hL lb' hlb' c' hc' with hD | ⟨lb, hlb, c, hc, h1, h2, -⟩
      · obtain ⟨he, hu, -⟩ := hDv c' hD
        rw [he, hu] at hx
        simp at hx
      · rcases hx with ⟨e, he, hx⟩ | hx
        · rcases h1 e he x hx with ⟨e₀, he₀, hx₀⟩ | h
          · exact .inl (List.mem_flatMap.2 ⟨lb, hlb, List.mem_append_left _
              (List.mem_flatMap.2 ⟨c, hc, List.mem_append_left _
                  (List.mem_flatMap.2 ⟨e₀, he₀, hx₀⟩)⟩)⟩)
          · exact .inr h
        · rcases h2 x hx with h | h
          · exact .inl (List.mem_flatMap.2 ⟨lb, hlb, List.mem_append_left _
              (List.mem_flatMap.2 ⟨c, hc, List.mem_append_right _ h⟩)⟩)
          · exact .inr h
    · rcases hT lb' hlb' with ht | ⟨lb, hlb, ht⟩
      · rw [ht] at hx
        simp [DetTransferCmd.goto, HasFvars.getFvars, LExpr.LExpr.getVars, HasBool.tt] at hx
      · exact .inl (List.mem_flatMap.2 ⟨lb, hlb, List.mem_append_right _ (by rw [← ht]; exact hx)⟩)
  · simp only [Body.declared, List.mem_flatMap] at hx
    obtain ⟨lb', hlb', c', hc', hx⟩ := hx
    rcases hL lb' hlb' c' hc' with hD | ⟨lb, hlb, c, hc, -, -, h3⟩
    · exact .inr ((hDv c' hD).2.2 x hx)
    · exact .inl (List.mem_flatMap.2 ⟨lb, hlb, List.mem_flatMap.2 ⟨c, hc, h3 x hx⟩⟩)
  · simp only [Body.declared, List.mem_flatMap] at hx ⊢
    obtain ⟨lb, hlb, c, hc, hx⟩ := hx
    have hnc : ∀ lhs q args md, c ≠ .call lhs q args md := fun _ _ _ _ he => by
      subst he; simp [IRCmd.declared] at hx
    obtain ⟨u₀, hm⟩ := lowerBlocks_mem u b.cfg.blocks lb hlb
    obtain ⟨lb'', hlb'', hsub'⟩ := hsub _ hm
    exact ⟨lb'', hlb'', c, hsub' c (mem_lowerCmds_of hnc u₀ _ hc), hx⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hn
    obtain ⟨lb'', hlb'', hc''⟩ := hsubD hent c hc
    obtain ⟨t, ty, rfl⟩ := hDinit c hc
    exact List.mem_flatMap.2 ⟨lb'', hlb'',
      List.mem_flatMap.2 ⟨_, hc'', by simp [IRCmd.declared]; rfl⟩⟩

end Vars

/-! ## The theorem -/

/-- The handler table check of a body without handlers succeeds. -/
private theorem checkHandlers_nil {Γ₀ : UnorderedProgram} {b : Body} (h : b.handlers = []) :
    b.checkHandlers Γ₀ = .ok () := by
  simp [Body.checkHandlers, h]
  rfl

/-- A name with the prefix of the temporaries has its list prefix. -/
private theorem tempPfx_toList {s : String} (h : tempPfx.isPrefixOf s = true) :
    tempPfx.toList.isPrefixOf s.toList := by
  unfold String.isPrefixOf at h
  rw [String.startsWith_string_iff] at h
  exact List.isPrefixOf_iff_prefix.mpr h

/-- **`InoutArgs` over-approximates its input.** For a program of the premises (`InoutPre`):
from the same initial environment, which holds only safe references in a closed heap and under
whose factory every ground type has a value safe in every heap (`InoutRin`) (the input's gate is
`params` extended with the prefix of the temporaries), every run of the input from an entry
(`FramePre`) has a run of the output from the lowered entry (`lowerFrame`), event by event up to
the stores of the conditions (`HeapExplicit.heapTraceRel`), and a run that ends has one that ends
in a store that agrees with the input's wherever the input's is defined (`EnvStoreAgree`); the
initial environment is well formed for the output. -/
theorem inoutArgs_overapproximates {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    (hpre : InoutPre Γ) (params : Core.Logic.InitEnvWFParams) :
    OverapproximatesTracesUptoWhen HeapExplicit.heapTraceRel (InoutRin Γ) EnvStoreAgree
      (EventLang.cortex (.unordered Γ)) (EventLang.cortex (.unordered Γ'))
      (lowerFrame Γ) (FramePre Γ) (params.extend [tempPfx]) params := by
  obtain rfl := run_eq hrun
  have hc := hpre.simCtx
  intro st st' hT hfp ρ₀ ρ₀' hρ hwf
  obtain ⟨⟨rfl, hsafe⟩, hclosed, hsv⟩ := hρ
  obtain ⟨⟨p, hpf, hpb, hpin, hpout⟩, hposts, hent⟩ := hfp
  have hp := List.mem_of_find?_eq_some hpf
  have hu : Γ.globals.map (·.1.name) ++ (st.frame.inputs ++ st.frame.outputs).map (·.name) ++
      st.frame.body.assignedNames = usedOf Γ p st.frame.body := by
    simp [usedOf, ← hpin, ← hpout, List.map_map]; rfl
  simp only [lowerFrame, hu] at hT
  cases hT
  -- the input binds no temporary
  have hfree : ∀ y : Core.Expression.Ident, IsTemp y = true → ρ₀.store y = none := by
    intro y hy
    refine Option.eq_none_iff_forall_ne_some.2 fun v hv => ?_
    have hne : y ≠ entryHeapVar := by
      rintro rfl
      have hq := tempPfx_toList hy
      simp [tempPfx, entryHeapVar, List.isPrefixOf] at hq
    exact hwf.reservedFresh y hne (by simp [hv]) tempPfx (List.mem_append_left _ (.head _))
      (tempPfx_toList hy)
  -- the frames
  let b' := lowerBody Γ (usedOf Γ p st.frame.body) st.frame.body
  have hq : st.frame.procOf (Cx Γ) = p := Frame.procOf_eq hpf hpb
  have hq' : ({ st.frame with body := b' } : Frame).procOf (Cx' Γ) = lowerProc Γ p :=
    Frame.procOf_eq (Γ := Cx' Γ) (by rw [SimCtx.findProcedure_eq]; exact congrArg _ hpf)
      (by simp [b', lowerProc, hpb])
  obtain ⟨⟨hE, hX, hV⟩, ⟨hE', hX', hV'⟩⟩ := hc.checks hp
  let fr := st.frame.toFr (Cx Γ)
  let fr' := ({ st.frame with body := b' } : Frame).toFr (Cx' Γ)
  have hv : fr.vars = [] := by show procVars _ _ = _; rw [hq, hV]
  have hv' : fr'.vars = [] := by show procVars _ _ = _; rw [hq', hV']
  have he : fr.exits = [] := by show exitChecks _ _ = _; rw [hq, hX]
  have he' : fr'.exits = [] := by show exitChecks _ _ = _; rw [hq', hX']
  have hfr := hc.frRel_of hp hpb (usedOf Γ p st.frame.body) (fr := fr) (fr' := fr') rfl rfl rfl
    hv hv' he he'
  have hfty : FrTyped (Cx Γ) (HeapExplicit.declAnn (Cx Γ) p st.frame.body) fr :=
    frTyped_of hc.typed hp hpb rfl (by rw [he]; exact nofun)
  have hstart := hc.frame_start hfty.cmds (fun lb hlb c hcm => hc.cmd_ok hp hpb hlb hcm)
    (usedOf Γ p st.frame.body) (fr := fr) (fr' := fr') rfl rfl hv he hv' he'
    (s₀ := ⟨ρ₀, entryHeap ρ₀.factory ρ₀.store, none⟩) hwf.toWellFormedSemanticEval hsv rfl hfree
  have hsf : CState.Safe (Cx Γ) ρ₀.factory ⟨ρ₀, entryHeap ρ₀.factory ρ₀.store, none⟩ := by
    refine ⟨rfl, fun x v hx => ?_, hclosed⟩
    by_cases hxe : x = entryHeapVar
    · subst hxe
      have hv : entryHeap ρ₀.factory ρ₀.store = v := by
        simp only [entryHeap, show ρ₀.store entryHeapVar = some v from hx, Option.getD_some]
      exact .inl (safeRef_of_isOfTy (hv ▸ (entryHeap_spec hwf).1) (by decide) (by decide)
        (by decide))
    · exact .inl (hsafe x v hxe hx)
  have key : ∀ c τ, ReflTransTrace (StepCortex (Cx Γ) (EvalIRCmd (Cx Γ)))
      (.atBlock (fr.cfg (Cx Γ)) st.frame.body.cfg.entry ⟨ρ₀, entryHeap ρ₀.factory ρ₀.store, none⟩)
        τ c →
      ∃ c' τ', ReflTransTrace (StepCortex (Cx' Γ) (EvalIRCmd (Cx' Γ)))
        (.atBlock (fr'.cfg (Cx' Γ)) b'.cfg.entry ⟨ρ₀, entryHeap ρ₀.factory ρ₀.store, none⟩) τ' c' ∧
        EvRel τ τ' ∧ CfgRel Γ (declTy Γ (lowerBlocks Γ (usedOf Γ p st.frame.body)
          st.frame.body.cfg.blocks).1) fr fr' c c' := fun c τ htr =>
    hc.trace_sim htr _ _ _ _ _ hfr hwf.toWellFormedSemanticEval hsv hwf.heapApi rfl
      ⟨frTyped_cfg hfty, rfl, HeapExplicit.initial_typed (Γ := Cx Γ) hwf hpf⟩ hsf _ hstart
  have hE₀ : entryChecks (Program.unordered Γ).ctx (st.frame.procOf (Cx Γ)) = [] := by
    rw [hq]; exact hE
  have hE₁ : entryChecks (Program.unordered (lowerProg Γ)).ctx
      (({ st.frame with body := b' } : Frame).procOf (Cx' Γ)) = [] := by
    rw [hq']; exact hE'
  have hrun : ∀ {τ d}, (EventLang.cortex (.unordered Γ)).traceStar
      ((EventLang.cortex (.unordered Γ)).stmtCfg st ρ₀) τ d →
      ∃ d' τ', (EventLang.cortex (.unordered (lowerProg Γ))).traceStar
        ((EventLang.cortex (.unordered (lowerProg Γ))).stmtCfg
          { st with frame := { st.frame with body := b' } } ρ₀) τ' d' ∧
        EvRel τ τ' ∧ ∀ ρ, d = .done ρ → ∃ ρ', d' = .done ρ' ∧ EnvStoreAgree ρ ρ' := by
    intro τ d htr
    rcases StepProc.run_cases htr with ⟨c, rfl, h'⟩ | ⟨s, evs₁, rfl, h', rfl⟩
    · rcases cortex_entryCfg_split h' with ⟨cs₁, cs₂, hcs, rfl, rfl⟩ | ⟨τ₂, rfl, h₂⟩
      · obtain rfl : cs₁ = [] := (List.append_eq_nil_iff.1 (hcs.symm.trans hE₀)).1
        exact ⟨_, [], .refl _, .nil, fun _ h => nomatch h⟩
      · obtain ⟨c', τ', htr', hrel, -⟩ := key _ _ h₂
        have hr := cortex_entryCfg_run (st := { st.frame with body := b' }) htr'
        rw [hE₁] at hr
        rw [hE₀]
        exact ⟨_, _, StepProc.run_running hr, hrel, fun _ h => nomatch h⟩
    · rcases cortex_entryCfg_split h' with ⟨cs₁, cs₂, -, -, h⟩ | ⟨τ₂, rfl, h₂⟩
      · cases h
      obtain ⟨c', τ', htr', hrel, hcfg⟩ := key _ _ h₂
      cases c' <;> simp only [CfgRel] at hcfg
      have hr := cortex_entryCfg_run (st := { st.frame with body := b' }) htr'
      rw [hE₁] at hr
      rw [hE₀]
      refine ⟨_, _, StepProc.run_done hr,
        hrel.append (ensures_rel (fun post hpost x hx => (hposts post hpost x hx).1) hcfg),
        fun _ h => ?_⟩
      cases h
      refine ⟨_, rfl, fun y hy => ?_⟩
      have hd : (s.env.store y).isSome := by simpa [SemanticStore.varsDefined] using hy
      cases hyt : IsTemp y
      · exact (hcfg.agree y hyt).symm
      · rw [hcfg.free y hyt] at hd; cases hd
  have hterm : ∀ ρ' τ, (EventLang.cortex (.unordered Γ)).traceStar
      ((EventLang.cortex (.unordered Γ)).stmtCfg st ρ₀) τ (.done ρ') →
      ∃ ρ'' τ', (EventLang.cortex (.unordered (lowerProg Γ))).traceStar
        ((EventLang.cortex (.unordered (lowerProg Γ))).stmtCfg
          { st with frame := { st.frame with body := b' } } ρ₀) τ' (.done ρ'') ∧
        EnvStoreAgree ρ' ρ'' ∧ HeapExplicit.heapTraceRel τ τ' := by
    intro ρ' τ htr
    obtain ⟨d', τ', htr', hrel, hd⟩ := hrun htr
    obtain ⟨ρ'', rfl, hag⟩ := hd ρ' rfl
    exact ⟨ρ'', τ', htr', hag, hrel.heapTraceRel⟩
  refine ⟨fun cfg τ htr => (hrun htr).elim fun d' ⟨τ', h1, h2, _⟩ =>
    ⟨d', τ', h1, h2.heapTraceRel⟩, hterm, fun _ ρ' τ htr => hterm ρ' τ htr, ?_⟩
  obtain ⟨hU, hDc, hDb, hDt⟩ := lowerBody_vars (Γ := Γ) (u := usedOf Γ p st.frame.body) hent
  obtain ⟨-, hpfx, -⟩ := lowerBlocks_names Γ (usedOf Γ p st.frame.body) st.frame.body.cfg.blocks
  have hb' : ∀ {q : Procedure} {c : Body}, q.body = some c →
      (lowerProc Γ q).body = some (lowerBody Γ (usedOf Γ q c) c) := fun h => by
    simp [lowerProc, h]
  exact
    { toWellFormedSemanticEval := hwf.toWellFormedSemanticEval
      storeWellDefined := hwf.storeWellDefined
      refTag := by
        show RefTagModel (Cx' Γ) _
        rw [cx'_eq]; exact refTag_procs (arrayTysKept_lower Γ) hwf.refTag
      heapApi := by
        show HeapApiModel (Cx' Γ) _
        rw [cx'_eq]; exact heapApi_procs (arrayTysKept_lower Γ) hwf.heapApi
      procsWF := fun q' hq' c' hc' => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq'
        cases hqb : q.body with
        | none => simp [lowerProc, hqb] at hc'
        | some c =>
          rw [hb' hqb] at hc'
          cases hc'
          obtain ⟨hi, ho, -⟩ := hwf.procsWF q hq c hqb
          exact ⟨hi, ho,
            checkHandlers_nil (by rw [lowerBody_handlers]; exact hc.handlers q hq c hqb)⟩
      entryHandlers := checkHandlers_nil (by
        show (lowerBody Γ _ st.frame.body).handlers = []
        rw [lowerBody_handlers]; exact hc.handlers p hp _ hpb)
      entryReadsDefined := fun x hx hnd => by
        rcases hU x hx with hx | hx
        · exact hwf.entryReadsDefined x hx fun hd => hnd (hDb x hd)
        · exact absurd (hDt _ hx) hnd
      entryDeclaredUndefined := fun x hx => by
        rcases hDc x hx with hx | hx
        · exact hwf.entryDeclaredUndefined x hx
        · exact hfree x (hpfx _ hx).2
      globalsTyped := fun xt hxt => by
        have hg : xt ∈ Γ.globals := hxt
        rw [hc.glob] at hg; cases hg
      paramsTyped := fun q' hq' xt hxt v hv => by
        obtain ⟨q, hq, rfl⟩ :=
          Option.map_eq_some_iff.1 ((SimCtx.findProcedure_eq (Γ := Γ) _).symm.trans hq')
        show HasVal.valueOfTy (P := Core.Expression) ρ₀.factory v (eraseTy (Cx' Γ) xt.2)
        rw [SimCtx.eraseTy_eq]
        exact hwf.paramsTyped q hq xt hxt v hv
      inputsBound := Frame.inputsBound_of (st := st.frame) rfl (fun q' hq' => by
        obtain ⟨q, hq, rfl⟩ :=
          Option.map_eq_some_iff.1 ((SimCtx.findProcedure_eq (Γ := Γ) _).symm.trans hq')
        exact ⟨q, hq, rfl⟩) (fun _ h => h) hwf.inputsBound
      entryHeap := hwf.entryHeap
      entryRefsBound := fun q' hq' hin x hx => by
        obtain ⟨q, hq, rfl⟩ :=
          Option.map_eq_some_iff.1 ((SimCtx.findProcedure_eq (Γ := Γ) _).symm.trans hq')
        have hr : refInputs (Cx' Γ) (lowerProc Γ q) = refInputs (Cx Γ) q := by
          simp only [refInputs, SimCtx.eraseTy_eq]; rfl
        have hx' : x ∈ refInputs (Cx' Γ) (lowerProc Γ q) := hx
        rw [hr] at hx'
        exact hwf.entryRefsBound q hq hin x hx'
      reservedFresh := fun n hn hs pr hpr =>
        hwf.reservedFresh n hn hs pr (List.mem_append_right _ hpr) }

end -- public section

end Cortex.InoutArgs
