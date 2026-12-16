/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Counterexample.Pipeline
public import Strata.DL.Imperative.Counterexample.CexLiftProps

/-! # Soundness of lifting along a pipeline

A lifted counterexample is valid at the first phase's input when every phase's link
preserves validity at its own level.

Key theorems:
- `composeTargeted_sound`: a forward chain of preserving links composes to a valid outcome.
- `composeRuntime_eq_composeTargeted`: the runtime fold is `composeTargeted` over the
  carriers' targeted readings; `composeRuntime_state`: it ends in the state `runtimeState`
  unless its outcome is empty.
- `composeRuntime_sound`, `composeRuntime_sound_levels`, `composeRuntime_sound_levelsT`:
  end-to-end validity of the runtime fold, from a forward chain, from `LevelsOK` and from
  `LevelsOKT`.
- `levelsOKT_of_levelsOK`, `linkPreservesAt_unavailable`, `linkPreservesAt_of_map`.
- `linkPreservesAtT_buildWhere`: a carrier whose builder is replaced where a test fails
  (`RuntimeLink.buildWhere`) is valid when both carriers are.
- `levelsOKT_append_right`: per-level validity of a list of carriers holds for each suffix.
- `composeAcross_sound`, `composeAcross_sound_levelsT`: validity of a pipeline whose units
  change kind at one phase (lower chain, one link between the kinds, upper chain);
  `composeAcrossRuntime_sound`: the same for the runtime lift through a cross carrier.
- `unitStep_self`, `unitStep_eq_some`: `unitStep a b` relates exactly `a` to `b`.
-/

namespace Imperative.CexLift

public section

variable {Env U C Tgt : Type} {Top : U → C → Prop} {WF : C → Prop} {V : CexValidity Tgt C}

/-! ## Forward chains -/

/-- **Soundness of target-threading composition.**  Along a forward chain of preserving links
    from `st` to `st'`, an outcome valid for `t` at `st'` composes to one valid at `st` for the
    target rewritten along the chain (`targetIn links t`). -/
theorem composeTargeted_sound {links Ts} {st st' : U}
    (hchain : ForwardChainT Top WF V links Ts st st') (t : Tgt) (producer : Outcome C)
    (hproducer : Valid Top WF V t st' producer) :
    Valid Top WF V (targetIn links t) st
      (composeTargeted links hchain.inputUnits t producer) := by
  induction hchain with
  | nil => exact hproducer
  | cons _ _ links _ st mid _ hpres hstep _ ih =>
    simp only [ForwardChainT.inputUnits, composeTargeted, composeStep, composeCross]
    split
    · exact valid_nil _ st _
    exact hpres (targetIn links t) st mid hstep _ (ih hproducer)

/-! ## The runtime fold -/

variable [LiftUnit U]

/-- Rewriting `target` along the carriers' targeted readings gives the target of
    `runtimeState`. -/
theorem targetIn_toTargeted (env : Env) (target : Tgt) (procName0 : Option String)
    (links : List (RuntimeLink Env U C Tgt)) :
    targetIn (runtimeTargeted env target procName0 links) target
      = (runtimeState target procName0 links).1 := by
  induction links with
  | nil => rfl
  | cons l ls ih => cases l <;> simp [targetIn, runtimeTargeted, runtimeState,
      RuntimeLink.toTargeted, ih]

/-- The runtime fold ends with the outcome of `composeTargeted` over the carriers' targeted
    readings at `runtimeUnits`, and, unless that outcome is empty, with the state
    `runtimeState`. -/
private theorem runtimeFold_eq (target : Tgt) (env : Env) (initial : Outcome C)
    (procName0 : Option String) (links : List (RuntimeLink Env U C Tgt)) :
    let r := links.reverse.foldl (composeRuntime.step env) (initial, target, procName0)
    r.1 = composeTargeted (runtimeTargeted env target procName0 links)
        (runtimeUnits target procName0 links) target initial ∧
      (r.1.chain = [] ∨ r.2 = runtimeState target procName0 links) := by
  induction links with
  | nil => simp [runtimeState, runtimeTargeted, runtimeUnits, composeTargeted]
  | cons l ls ih =>
    simp only [List.reverse_cons, List.foldl_append] at *
    generalize ls.reverse.foldl _ _ = r at *
    obtain ⟨o, t, n⟩ := r
    obtain ⟨rfl, hstate⟩ := ih
    simp only [List.foldl_cons, List.foldl_nil, runtimeTargeted, runtimeUnits, composeTargeted,
      composeRuntime.step]
    split <;> rcases l with _ | _ | _ <;> grind [composeCross, runtimeState, targetIn,
      BackLink.empty, RuntimeLink.toTargeted, targetIn_toTargeted, Outcome.empty, Outcome.chain,
      composeCross_of_ne, Outcome.chain_eq_nil, Claim.get?]

/-- The runtime fold is `composeTargeted` over the carriers' targeted readings at the units
    the fold lifts at. -/
theorem composeRuntime_eq_composeTargeted (target : Tgt) (env : Env)
    (links : List (RuntimeLink Env U C Tgt)) (initial : Outcome C)
    (procName0 : Option String := none) :
    composeRuntime target env links initial procName0
      = composeTargeted (runtimeTargeted env target procName0 links)
          (runtimeUnits target procName0 links) target initial :=
  (runtimeFold_eq target env initial procName0 links).1

/-- The runtime fold ends either with the empty outcome or in the state `runtimeState`: the
    target and procedure name a chain continuing above these carriers starts from. -/
theorem composeRuntime_state (target : Tgt) (env : Env) (links : List (RuntimeLink Env U C Tgt))
    (initial : Outcome C) (procName0 : Option String) :
    (links.reverse.foldl (composeRuntime.step env) (initial, target, procName0)).1.chain = [] ∨
      (links.reverse.foldl (composeRuntime.step env) (initial, target, procName0)).2
        = runtimeState target procName0 links :=
  (runtimeFold_eq target env initial procName0 links).2

omit [LiftUnit U] in
/-- An unavailable carrier's reading preserves validity along any forward map. -/
theorem toTargeted_unavailable_preserves (env : Env) (phase : String) (T : U → Option U)
    (procName : Option String) :
    TargetedPreserves Top WF V T
      ((RuntimeLink.unavailable phase : RuntimeLink Env U C Tgt).toTargeted env procName) :=
  fun t => BackLink.empty_preserves phase t t T

/-- **End-to-end validity from a forward chain.**  Given a forward chain of the carriers'
    targeted readings from `st` to `st'` whose input units are those the fold lifts at, a
    producer outcome valid at `st'` lifts to an outcome valid at `st` for the target as
    rewritten along the pipeline. -/
theorem composeRuntime_sound (env : Env) (links : List (RuntimeLink Env U C Tgt))
    (Ts : List (U → Option U)) (st st' : U) (target : Tgt) (procName0 : Option String)
    (hchain : ForwardChainT Top WF V (runtimeTargeted env target procName0 links) Ts st st')
    (hunits : hchain.inputUnits = runtimeUnits target procName0 links)
    (producer : Outcome C) (hproducer : Valid Top WF V target st' producer) :
    Valid Top WF V (runtimeState target procName0 links).1 st
      (composeRuntime target env links producer procName0) := by
  rw [composeRuntime_eq_composeTargeted _ env _ _ procName0, ← hunits,
    ← targetIn_toTargeted env _ procName0]
  exact composeTargeted_sound hchain target producer hproducer

/-! ## The chain of levels -/

variable [DecidableEq U]

omit [LiftUnit U] in
/-- `unitStep a b` sends `a` to `b`. -/
theorem unitStep_self {UOut : Type} (a : U) (b : UOut) : unitStep a b a = some b := by
  simp [unitStep]

omit [LiftUnit U] in
/-- `unitStep a b` relates only `a` to `b`. -/
theorem unitStep_eq_some {UOut : Type} {a u : U} {b u' : UOut} (h : unitStep a b u = some u') :
    u = a ∧ u' = b := by
  simp only [unitStep] at h
  split at h <;> simp_all

/-- `levelChain` traverses the given units. -/
private theorem levelChain_inputUnits (env : Env) (last : U) (target : Tgt)
    (procName0 : Option String) :
    ∀ (links : List (RuntimeLink Env U C Tgt)) (units : List U)
      (h : LevelsOK Top WF V env last links units),
      (levelChain Top WF V env last target procName0 links units h).inputUnits = units
  | [], [], _ => rfl
  | _ :: ls, _ :: us, h => by
    simp [levelChain, ForwardChainT.inputUnits,
      levelChain_inputUnits env _ target procName0 ls us h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [LevelsOK] at h

/-- **End-to-end validity from per-level validity** (`LevelsOK` at the units the fold lifts
    at). -/
theorem composeRuntime_sound_levels (env : Env) (links : List (RuntimeLink Env U C Tgt))
    (target : Tgt) (procName0 : Option String) (st' : U)
    (h : LevelsOK Top WF V env st' links (runtimeUnits target procName0 links))
    (producer : Outcome C) (hproducer : Valid Top WF V target st' producer) :
    Valid Top WF V (runtimeState target procName0 links).1
      ((runtimeUnits target procName0 links).headD st')
      (composeRuntime target env links producer procName0) :=
  composeRuntime_sound env links _ _ _ target procName0
    (levelChain Top WF V env st' target procName0 _ _ h)
    (levelChain_inputUnits env _ _ _ _ _ h) producer hproducer

/-- **End-to-end validity from per-level validity for the lifted target** (`LevelsOKT`). -/
theorem composeRuntime_sound_levelsT (env : Env) (target : Tgt) (procName0 : Option String)
    (st' : U) :
    ∀ (links : List (RuntimeLink Env U C Tgt)), LevelsOKT Top WF V env st' target procName0 links →
    ∀ (producer : Outcome C), Valid Top WF V target st' producer →
      Valid Top WF V (runtimeState target procName0 links).1
        ((runtimeUnits target procName0 links).headD st')
        (composeRuntime target env links producer procName0)
  | [], _, _, hp => hp
  | l :: ls, ⟨hl, hls⟩, producer, hp => by
    have ih := composeRuntime_sound_levelsT env target procName0 st' ls hls producer hp
    rw [composeRuntime_eq_composeTargeted target env _ _ procName0] at ih ⊢
    obtain ⟨u, hu⟩ : ∃ u, runtimeUnits target procName0 (l :: ls) =
        u :: runtimeUnits target procName0 ls := ⟨_, rfl⟩
    rw [hu] at hl ⊢
    have hst : (runtimeState target procName0 (l :: ls)).1 =
        (l.toTargeted env (runtimeState target procName0 ls).2).upstream
          (runtimeState target procName0 ls).1 := by
      cases l <;> rfl
    simp only [runtimeTargeted, composeTargeted, composeStep, composeCross, targetIn,
      targetIn_toTargeted env target procName0, hst] at ih ⊢
    split
    · exact valid_nil _ _ _
    · exact hl _ _ (unitStep_self _ _) _ ih

/-- `LevelsOK` at the units the fold lifts at gives `LevelsOKT`. -/
theorem levelsOKT_of_levelsOK (env : Env) (last : U) (target : Tgt)
    (procName0 : Option String) :
    ∀ links : List (RuntimeLink Env U C Tgt),
      LevelsOK Top WF V env last links (runtimeUnits target procName0 links) →
      LevelsOKT Top WF V env last target procName0 links
  | [], _ => trivial
  | l :: ls, h => by
    simp only [runtimeUnits, LevelsOK] at h
    exact ⟨h.1 _ _, levelsOKT_of_levelsOK env last target procName0 ls h.2⟩

/-- **Per-level validity holds for each suffix**: `LevelsOKT` of `l1 ++ l2` gives it for `l2`,
    at the same final unit, target and procedure name. -/
theorem levelsOKT_append_right {env : Env} {last : U} {target : Tgt}
    {procName0 : Option String} :
    ∀ (l1 l2 : List (RuntimeLink Env U C Tgt)),
      LevelsOKT Top WF V env last target procName0 (l1 ++ l2) →
      LevelsOKT Top WF V env last target procName0 l2
  | [], _, h => h
  | _ :: l1, l2, h => levelsOKT_append_right l1 l2 h.2

omit [LiftUnit U] in
/-- A carrier whose readings preserve validity along `T` is valid at every pair `T`
    relates. -/
theorem linkPreservesAt_of_map {env : Env} {link : RuntimeLink Env U C Tgt} {T : U → Option U}
    {a b : U} (h : ∀ procName, TargetedPreserves Top WF V T (link.toTargeted env procName))
    (hab : T a = some b) : LinkPreservesAt Top WF V env link a b := by
  intro procName t u u' hu o ho
  obtain ⟨rfl, rfl⟩ := unitStep_eq_some hu
  exact h procName t u u' hab o ho

omit [LiftUnit U] in
/-- An unavailable carrier is valid at every unit pair. -/
theorem linkPreservesAt_unavailable (env : Env) (phase : String) (a b : U) :
    LinkPreservesAt Top WF V env (RuntimeLink.unavailable phase : RuntimeLink Env U C Tgt) a b :=
  fun _ => toTargeted_unavailable_preserves env phase _ _

omit [LiftUnit U] in
/-- A carrier whose builder is replaced, where `test` is false, by the builder of `other`
    (`RuntimeLink.buildWhere`) is valid at `(a, b)` for the target `t` and procedure name `n`
    when `link` and `other` both are and map `t` to the same upstream target. -/
theorem linkPreservesAtT_buildWhere {env : Env}
    {test : Tgt → Option String → Bool} {link other : RuntimeLink Env U C Tgt} {t : Tgt}
    {n : Option String} {a b : U} (hup : link.upstream t n = other.upstream t n)
    (hl : LinkPreservesAtT Top WF V env link t n a b)
    (ho : LinkPreservesAtT Top WF V env other t n a b) :
    LinkPreservesAtT Top WF V env (link.buildWhere test other) t n a b := by
  cases link <;> cases other <;>
    simp only [LinkPreservesAtT, RuntimeLink.toTargeted, RuntimeLink.buildWhere,
      RuntimeLink.builder, RuntimeLink.upstream] at hup hl ho ⊢ <;>
    first | exact hl | (split <;> first | exact hl | (rw [hup]; exact ho))

/-! ## Chains across a change of kind

A pipeline whose units change kind at one phase (e.g. statement units below symbolic
execution, CFG units above it) lifts through three parts: the lower chain, one link between
the two kinds (`composeCross`), and the upper chain.  Each part's validity composes. -/

/-- **Validity across a change of kind**, from any valid lower outcome.  An outcome valid
    for `tS` at the lower unit `uS`, lifted through a preserving link from `uC`
    (`T uC = some uS`) and then through upper carriers valid at every level (`LevelsOKT`),
    is valid at the first upper unit (`uC` when there are no upper carriers) for the target
    as rewritten along the upper chain.  `tC`, `uC` and `procName` are where the upper chain
    starts; `composeRuntime_state` gives the lower fold's final target and procedure name. -/
theorem composeAcross_sound {US CS TgtS EnvC UC CC TgtC : Type} [DecidableEq UC] [LiftUnit UC]
    {TopS : US → CS → Prop} {WFS : CS → Prop} {VS : CexValidity TgtS CS}
    {TopC : UC → CC → Prop} {WFC : CC → Prop} {VC : CexValidity TgtC CC}
    {tS : TgtS} {uS : US} {lower : Outcome CS}
    (hlower : Valid TopS WFS VS tS uS lower)
    {T : UC → Option US} {cross : BackLink UC CC CS} {tC : TgtC} {uC : UC}
    (hcross : PreservesOf TopC WFC VC TopS WFS VS tS tC T cross) (hT : T uC = some uS)
    (env : EnvC) (procName : Option String) (links : List (RuntimeLink EnvC UC CC TgtC))
    (hlevels : LevelsOKT TopC WFC VC env uC tC procName links) :
    Valid TopC WFC VC (runtimeState tC procName links).1
      ((runtimeUnits tC procName links).headD uC)
      (composeRuntime tC env links (composeCross uC lower cross) procName) :=
  composeRuntime_sound_levelsT env tC procName uC links hlevels _
    (composeCross_sound hcross hT hlower)

/-- **End-to-end validity across a change of kind**, with both chains given as runtime
    folds (`composeRuntime`; for a lower chain of another carrier type, use
    `composeAcross_sound` with that chain's own soundness theorem).  A
    producer outcome valid for `target` at the last lower unit `last`, lifted through lower
    carriers valid at every level, one preserving link between the two kinds from `uC` to the
    first lower unit, and upper carriers valid at every level, is valid at the first upper
    unit.  The link is preserving for the lower target the fold reaches (`runtimeState`). -/
theorem composeAcross_sound_levelsT {EnvS US CS TgtS EnvC UC CC TgtC : Type}
    [DecidableEq US] [LiftUnit US] [DecidableEq UC] [LiftUnit UC]
    {TopS : US → CS → Prop} {WFS : CS → Prop} {VS : CexValidity TgtS CS}
    {TopC : UC → CC → Prop} {WFC : CC → Prop} {VC : CexValidity TgtC CC}
    (envS : EnvS) (target : TgtS) (procNameS : Option String) (last : US)
    (lowerLinks : List (RuntimeLink EnvS US CS TgtS))
    (hlower : LevelsOKT TopS WFS VS envS last target procNameS lowerLinks)
    (producer : Outcome CS) (hproducer : Valid TopS WFS VS target last producer)
    {T : UC → Option US} {cross : BackLink UC CC CS} {tC : TgtC} {uC : UC}
    (hcross : PreservesOf TopC WFC VC TopS WFS VS
      (runtimeState target procNameS lowerLinks).1 tC T cross)
    (hT : T uC = some ((runtimeUnits target procNameS lowerLinks).headD last))
    (envC : EnvC) (procNameC : Option String) (upperLinks : List (RuntimeLink EnvC UC CC TgtC))
    (hupper : LevelsOKT TopC WFC VC envC uC tC procNameC upperLinks) :
    Valid TopC WFC VC (runtimeState tC procNameC upperLinks).1
      ((runtimeUnits tC procNameC upperLinks).headD uC)
      (composeRuntime tC envC upperLinks
        (composeCross uC (composeRuntime target envS lowerLinks producer procNameS) cross)
        procNameC) :=
  composeAcross_sound
    (composeRuntime_sound_levelsT envS target procNameS last lowerLinks hlower producer hproducer)
    hcross hT envC procNameC upperLinks hupper

/-- **End-to-end validity of the lift across a change of kind** (`composeAcrossRuntime`).  If
    the lower carriers are valid at every level (`LevelsOKT`), the cross carrier is valid at
    its unit pair for the target and name the lower carriers reach (`CrossPreservesAt`), and
    the upper carriers are valid at every level from the cross carrier's unit, target and
    name, then a producer outcome valid at the last lower unit `last` lifts to an outcome valid
    at the first upper unit, for the target as rewritten along the whole pipeline. -/
theorem composeAcrossRuntime_sound {Env US CS TgtS UC CC TgtC : Type}
    [DecidableEq US] [LiftUnit US] [DecidableEq UC] [LiftUnit UC]
    {TopS : US → CS → Prop} {WFS : CS → Prop} {VS : CexValidity TgtS CS}
    {TopC : UC → CC → Prop} {WFC : CC → Prop} {VC : CexValidity TgtC CC}
    (env : Env) (target : TgtS) (procName0 : Option String) (last : US)
    (lower : List (RuntimeLink Env US CS TgtS)) (x : RuntimeCrossLink Env UC CC TgtC CS TgtS)
    (upper : List (RuntimeLink Env UC CC TgtC))
    (hlower : LevelsOKT TopS WFS VS env last target procName0 lower)
    (hcross : CrossPreservesAt TopC WFC VC TopS WFS VS env x
      (runtimeState target procName0 lower).1 (runtimeState target procName0 lower).2
      (x.sourceUnit (runtimeState target procName0 lower).1 (runtimeState target procName0 lower).2)
      ((runtimeUnits target procName0 lower).headD last))
    (hupper : LevelsOKT TopC WFC VC env
      (x.sourceUnit (runtimeState target procName0 lower).1 (runtimeState target procName0 lower).2)
      (x.upstreamTarget (runtimeState target procName0 lower).1
        (runtimeState target procName0 lower).2)
      (x.rename (runtimeState target procName0 lower).1 (runtimeState target procName0 lower).2)
      upper)
    (producer : Outcome CS) (hproducer : Valid TopS WFS VS target last producer) :
    Valid TopC WFC VC
      (runtimeState (x.upstreamTarget (runtimeState target procName0 lower).1
          (runtimeState target procName0 lower).2)
        (x.rename (runtimeState target procName0 lower).1 (runtimeState target procName0 lower).2)
        upper).1
      ((runtimeUnits (x.upstreamTarget (runtimeState target procName0 lower).1
          (runtimeState target procName0 lower).2)
        (x.rename (runtimeState target procName0 lower).1 (runtimeState target procName0 lower).2)
        upper).headD
        (x.sourceUnit (runtimeState target procName0 lower).1
          (runtimeState target procName0 lower).2))
      (composeAcrossRuntime env target procName0 lower x upper producer) :=
  composeAcross_sound_levelsT env target procName0 last lower hlower producer hproducer hcross
    (unitStep_self _ _) env _ upper hupper

end -- public section

end Imperative.CexLift
