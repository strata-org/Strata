/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.OldLoc
public import Strata.DL.Str.Convert
import Strata.DL.Str.ConvertProps
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LExprWFProps
import all Strata.DL.Lambda.LExprTypedBeta
import all Strata.DL.Lambda.DenoteEval.LExprDenoteBeta
import Strata.DL.Lambda.Denote.LExprDenoteProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps

/-! # The meaning of time binders: elaboration into reader monads

A Cortex expression is elaborated into a Lambda term over two extra types, `$Stamp` (the time
stamps) and `Heap`. A mutable variable `x : A` is read as a function `x̂ : $Stamp → A` (the free
variable `x` at the type `$Stamp → A`), applied to a stamp; the heap is the function
`ĥ : $Stamp → Heap` (the free variable `$heap`). An annotation `e : A` elaborates to a term of
the double reader monad `M A := ($Stamp → Heap) → $Stamp → A`; the time binder `e@t` is
`λ h _. e h t`; a call of a function that reads state passes it the heap and the globals at the
ambient stamp. An annotation is checked as `elab e ĥ current` (`LocExpr.elabAnnot`).

The elaboration (`LocExpr.elabC`) re-indexes the bound variables of the expression through a
context of its binders and of the monad's binder pairs, so it needs no lifting. Its normal form
(`norm`) contracts the monad's redexes `(λ (h : $Stamp → Heap) (s : $Stamp). b) H t`, and only
those: the redexes of the expression itself stay. Naming (`name`) replaces `x̂ t` by the Core name
`t.ident x` and `ĥ t` by `t.ident $heap`.

Key theorems:
- `LocExpr.norm_elabC`, `norm_elabAnnot`: the normal form of the elaboration is the elaboration
  that builds no redex;
- `stampAbsFree_norm_elabAnnot`: the normal form of an annotation has no abstraction over
  `$Stamp`;
- `denoteEval_norm`: a term that evaluates keeps its value under normalization;
- `name_norm_elabAnnot`: the named normal form of an annotation is its erasure
  `LocExpr.lower`; `name_norm_elabPure` and `name_elabPure` for computations;
- `ceval_eq_elabAnnot`: so the erasure evaluates as the named normal form, and
  `ceval_stamp_elabAnnot`, `name_norm_elabAnnot_eq` carry `ceval_stamp` and the push laws to the
  meaning; `ceval_immutable_elabAnnot`: an immutable variable may be elaborated as a value;
- `denote_name`: naming preserves denotation, `x̂ t` under the stamp environment against
  `t.ident x` at the reads `TypeCheck.stampReads`; `ceval_denote_elabAnnot`: so `ceval` gives the
  denotation of the normal form of the annotation, with `x̂` the function from the stamps to the
  values of `x`, under premises asked only at the reads of the expression (`TypeCheck.annotReads`).

The theorems take the premise `LocExpr.noStampBinder`: no abstraction of the expression has a
type that erases to `$Stamp`, a type a program cannot write.
-/

namespace Cortex.Sem

open Lambda

public section

/-! ## Stamps and the elaboration -/

/-- The type of the labels of custom stamps: Core's code-point strings. -/
@[expose] def labelTy : LMonoTy := .tcons "cpString" []

/-- `$Stamp → a`: the type of a value that depends on the stamp. -/
@[expose] def hatTy (a : LMonoTy) : LMonoTy := .arrow stampTy a

/-- The result type of a type `$Stamp → a`, and any other type unchanged. -/
@[expose] def unhatTy : LMonoTy → LMonoTy
  | .tcons "arrow" [_, a] => a
  | t => t

/-- The datatype of the time stamps: one constructor for `entry`, one for `current`, and one for
the custom labels, applied to the label as a code-point string. -/
@[expose] def stampDatatype : LDatatype Unit where
  name := "$Stamp"
  typeArgs := []
  constrs := [{ name := ⟨"$stamp.entry", ()⟩, args := [] },
    { name := ⟨"$stamp.current", ()⟩, args := [] },
    { name := ⟨"$stamp.label", ()⟩, args := [(⟨"$label", ()⟩, labelTy)] }]
  constrs_ne := rfl

/-- The literal of a stamp: a constructor of `stampDatatype` for `entry` and `current`, and the
label constructor applied to the label, a code-point string, for a custom label. -/
@[expose] def stampLit : StateLabel → CExpr
  | .entry => .op Core.coreLoc ⟨"$stamp.entry", ()⟩ (some stampTy)
  | .current => .op Core.coreLoc ⟨"$stamp.current", ()⟩ (some stampTy)
  | .custom l => .app Core.coreLoc
      (.op Core.coreLoc ⟨"$stamp.label", ()⟩ (some (.arrow labelTy stampTy)))
      (.const Core.coreLoc (.strConst .codePoints (Strata.Str.StrOf.ofLeanString l)))

/-- The stamp a term is the literal of, its operators at the types of `stampLit`. -/
@[expose] def stampOf? : CExpr → Option StateLabel
  | .op _ o (some ty) =>
    if ty ≠ stampTy then none
    else if o.name = "$stamp.entry" then some .entry
    else if o.name = "$stamp.current" then some .current else none
  | .app _ (.op _ o (some ty)) (.const _ (.strConst .codePoints s)) =>
    if o.name = "$stamp.label" ∧ ty = .arrow labelTy stampTy then
      (Strata.Str.StrOf.toLeanString? s).map .custom
    else none
  | _ => none

/-- The heap function `ĥ`: the free variable `$heap`. -/
@[expose] def hatHeap : CExpr := .read Core.coreLoc heapIdent none

/-- The position of the stamp binder of the innermost binder pair of the monad in a context of
binders, innermost first: `true` for a binder of the expression, `false` for a pair. -/
@[expose] def sIdx : List Bool → Option Nat
  | [] => none
  | false :: _ => some 0
  | true :: c => (sIdx c).map (· + 1)

/-- The de Bruijn index, in the context `c`, of the bound variable `i` of the expression. -/
@[expose] def bIdx : List Bool → Nat → Nat
  | [], i => i
  | true :: _, 0 => 0
  | true :: c, i + 1 => bIdx c i + 1
  | false :: c, i => bIdx c i + 2

/-- The heap function in the context `c`: the heap binder of the innermost pair, or `ĥ`. -/
@[expose] def heapAt (c : List Bool) : CExpr :=
  match sIdx c with
  | some i => .bvar Core.coreLoc (i + 1)
  | none => hatHeap

/-- The ambient stamp in the context `c`: the literal `t` when it is known, else the stamp
binder of the innermost pair. -/
@[expose] def stampAt (c : List Bool) : Option StateLabel → CExpr
  | some t => stampLit t
  | none => match sIdx c with
    | some i => .bvar Core.coreLoc i
    | none => stampLit .current

/-- `x s`: the value of the stamp-dependent `x` at the ambient stamp. -/
@[expose] def atStamp (c : List Bool) (st : Option StateLabel) (x : CExpr) : CExpr :=
  .app Core.coreLoc x (stampAt c st)

mutual
/-- The elaboration of a Cortex expression in the context `c`, at the ambient stamp `st` (the
literal, or the innermost pair's stamp binder), applied to the heap function and the stamp of
the context: a variable `x` with `isMut x` reads `x̂` at the stamp, any other variable is a value;
a field or element read reads the heap function at the stamp; a call of a function that reads
state passes `f$heap` the heap and the globals at the stamp. A time binder `e@t` is, with `mk`,
the monad's redex `(λ h s. e h s) H t` of the heap function `H` of the context, and without `mk`
the elaboration of `e` at the stamp `t`: the redex contracted. A quantifier is guarded as the
erasure guards it: over objects (`guardObj`), and by the range of its binder (`guardRangeAt`),
both reading the heap function at the stamp. -/
@[expose] def LocExpr.elabC (Γ : UnorderedProgram) (isMut : Core.CoreIdent → Bool) (mk : Bool) :
    LocExpr → List Bool → Option StateLabel → CExpr
  | .const m k, _, _ => .const m k
  | .op m o ty, c, st => match Γ.findStateFunc? o.name with
    | some f => LExpr.mkApp Core.coreLoc (.op Core.coreLoc ⟨f.heapName, ()⟩ (some (f.heapFnTy Γ)))
        (atStamp c st (heapAt c) ::
          f.globals.map fun g => atStamp c st (.read Core.coreLoc g.1 none))
    | none => .op m o (ty.map (eraseMono Γ))
  | .bvar m i, c, _ => .bvar m (bIdx c i)
  | .read m l ty, c, st => Location.elabC Γ isMut mk m ty l c st
  | .abs m n ty e, c, st =>
    .abs m n (ty.map (eraseMono Γ)) (LocExpr.elabC Γ isMut mk e (true :: c) st)
  | .quant m k n ty tr e, c, st =>
    .quant m k n (ty.map (eraseMono Γ)) (LocExpr.elabC Γ isMut mk tr (true :: c) st)
      (guardObj Γ ty k (atStamp (true :: c) st (heapAt (true :: c))) (.bvar m 0)
        (guardRangeAt Γ ty k (atStamp (true :: c) st (heapAt (true :: c)))
          (LocExpr.elabC Γ isMut mk e (true :: c) st)))
  | .app m f e, c, st => .app m (LocExpr.elabC Γ isMut mk f c st) (LocExpr.elabC Γ isMut mk e c st)
  | .ite m b t e, c, st =>
    .ite m (LocExpr.elabC Γ isMut mk b c st) (LocExpr.elabC Γ isMut mk t c st)
      (LocExpr.elabC Γ isMut mk e c st)
  | .eq m a b, c, st => .eq m (LocExpr.elabC Γ isMut mk a c st) (LocExpr.elabC Γ isMut mk b c st)
/-- The elaboration of the read of a location, as in `LocExpr.elabC`. -/
@[expose] def Location.elabC (Γ : UnorderedProgram) (isMut : Core.CoreIdent → Bool) (mk : Bool)
    (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    Location → List Bool → Option StateLabel → CExpr
  | .var x, c, st =>
    if isMut x then .app m (.read m x (ty.map (hatTy ∘ eraseMono Γ))) (stampAt c st)
    else .read m x (ty.map (eraseMono Γ))
  | .field r f, c, st =>
    match Γ.findField? f with
    | some d => readT (fieldMonoTy Γ d) (atStamp c st (heapAt c)) (LocExpr.elabC Γ isMut mk r c st)
        (fieldConst f (fieldMonoTy Γ d))
    | none => .app m (.app m unsupportedTerm (atStamp c st (heapAt c)))
        (LocExpr.elabC Γ isMut mk r c st)
  | .elem a i, c, st =>
    match ty with
    | some t => elemAtT (eraseMono Γ t) (atStamp c st (heapAt c))
        (LocExpr.elabC Γ isMut mk a c st) (LocExpr.elabC Γ isMut mk i c st)
    | none => .app m (.app m unsupportedTerm (atStamp c st (heapAt c)))
        (.app m (LocExpr.elabC Γ isMut mk a c st) (LocExpr.elabC Γ isMut mk i c st))
  | .stateAt e t, c, _ =>
    if mk then
      .app Core.coreLoc (.app Core.coreLoc (.abs Core.coreLoc "$h" (some (hatTy heapTy))
        (.abs Core.coreLoc "$s" (some stampTy) (LocExpr.elabC Γ isMut mk e (false :: c) none)))
        (heapAt c)) (stampLit t)
    else LocExpr.elabC Γ isMut mk e c (some t)
end

/-- The elaboration of an annotation `e : A` at the monad's type `M A`: `λ h s. e h s`. -/
@[expose] def LocExpr.elabM (Γ : UnorderedProgram) (isMut : Core.CoreIdent → Bool) (e : LocExpr) :
    CExpr :=
  .abs Core.coreLoc "$h" (some (hatTy heapTy))
    (.abs Core.coreLoc "$s" (some stampTy) (LocExpr.elabC Γ isMut true e [false] none))

/-- An annotation as it is checked: its elaboration applied to `ĥ` and the stamp `current`. -/
@[expose] def LocExpr.elabAnnot (Γ : UnorderedProgram) (isMut : Core.CoreIdent → Bool)
    (e : LocExpr) : CExpr :=
  .app Core.coreLoc (.app Core.coreLoc (LocExpr.elabM Γ isMut e) hatHeap) (stampLit .current)

/-- The elaboration of an expression used in a computation, read at the current state. -/
@[expose] def LocExpr.elabPure (Γ : UnorderedProgram) (e : LocExpr) : CExpr :=
  LocExpr.elabC Γ (fun _ => true) true e [] (some .current)

/-! ## Normalization and naming -/

/-- The contraction of the monad's redex `(λ h s. b) a t`. -/
@[expose] def contract (a t body : CExpr) : CExpr :=
  LExpr.betaReduceK 0 (fun _ => t) (LExpr.betaReduceK 1 (fun _ => a) body)

/-- The application of `f` to `b`, contracted when it is a redex of the monad: `f` is `(λ h s. b) a`
with a stamp binder `s : $Stamp`. -/
@[expose] def normApp (m : Core.ExpressionMetadata) (f b : CExpr) : CExpr :=
  match f with
  | .app _ (.abs _ _ _ (.abs _ _ (some ts) body)) a =>
    if ts = stampTy then contract a b body else .app m f b
  | _ => .app m f b

/-- The normal form of an elaborated term: every redex of the monad contracted, innermost first.
The redexes of the expression itself stay. -/
@[expose] def norm : CExpr → CExpr
  | .app m f a => normApp m (norm f) (norm a)
  | .abs m n ty b => .abs m n ty (norm b)
  | .quant m k n ty tr b => .quant m k n ty (norm tr) (norm b)
  | .ite m c t e => .ite m (norm c) (norm t) (norm e)
  | .eq m a b => .eq m (norm a) (norm b)
  | e => e

/-- Naming: `x̂ t`, the free variable `x` applied to the literal of the stamp `t`, becomes the
Core name `t.ident x` at the result type of `x̂`'s annotation. -/
@[expose] def name : CExpr → CExpr
  | .app m (.read m' x ann) s =>
    match stampOf? s with
    | some t => .read m' (t.ident x) (ann.map unhatTy)
    | none => .app m (.read m' x ann) (name s)
  | .app m f a => .app m (name f) (name a)
  | .abs m n ty b => .abs m n ty (name b)
  | .quant m k n ty tr b => .quant m k n ty (name tr) (name b)
  | .ite m c t e => .ite m (name c) (name t) (name e)
  | .eq m a b => .eq m (name a) (name b)
  | e => e

mutual
/-- Whether no abstraction of a Cortex expression has a type that erases to `$Stamp`. -/
@[expose] def LocExpr.noStampBinder (Γ : UnorderedProgram) : LocExpr → Bool
  | .const _ _ => true
  | .op _ _ _ => true
  | .bvar _ _ => true
  | .read _ l _ => Location.noStampBinder Γ l
  | .abs _ _ ty e => decide (ty.map (eraseMono Γ) ≠ some stampTy) && LocExpr.noStampBinder Γ e
  | .quant _ _ _ _ tr e => LocExpr.noStampBinder Γ tr && LocExpr.noStampBinder Γ e
  | .app _ f e => LocExpr.noStampBinder Γ f && LocExpr.noStampBinder Γ e
  | .ite _ c t e => LocExpr.noStampBinder Γ c && LocExpr.noStampBinder Γ t &&
      LocExpr.noStampBinder Γ e
  | .eq _ a b => LocExpr.noStampBinder Γ a && LocExpr.noStampBinder Γ b
/-- Whether no abstraction of a location's expressions has a type that erases to `$Stamp`. -/
@[expose] def Location.noStampBinder (Γ : UnorderedProgram) : Location → Bool
  | .var _ => true
  | .field r _ => LocExpr.noStampBinder Γ r
  | .elem a i => LocExpr.noStampBinder Γ a && LocExpr.noStampBinder Γ i
  | .stateAt e _ => LocExpr.noStampBinder Γ e
end


/-! ## Maps of the ranges of binders -/

section RangeMap
variable (F : CExpr → CExpr)
  (hop : ∀ m o ty, F (.op m o ty) = .op m o ty)
  (hc : ∀ m c, F (.const m c) = .const m c)
  (heq : ∀ m a b, F (.eq m a b) = .eq m (F a) (F b))
  (h1 : ∀ m m' o ty a, F (.app m (.op m' o ty) a) = .app m (.op m' o ty) (F a))
  (h2 : ∀ m m' m'' o ty a b,
    F (.app m (.app m' (.op m'' o ty) a) b) = .app m (.app m' (.op m'' o ty) (F a)) (F b))
  (hb0 : F (.bvar Core.coreLoc 0) = .bvar Core.coreLoc 0)
  (hg : ∀ g : CExpr, g.closed = true → stampAbsFree g = true → LExpr.lcAt 1 g = true → F g = g)
  (happ : ∀ g a : CExpr, g.closed = true → stampAbsFree g = true → LExpr.lcAt 1 g = true →
    F (.app Core.coreLoc g a) = .app Core.coreLoc g (F a))
include hop hc heq h1 h2 hb0 hg happ

/-- A map of terms that keeps operators, constants, the bound variable of the binder and the
constraints of ranges, maps the arguments of equations and of operators applied to one or two
arguments, and maps the argument of a constraint of a range applied to the heap, maps the range of
a binder (`rangeAt`) through its heap. -/
theorem rangeAt_map (Γ : UnorderedProgram) (ty : Option LMonoTy) (h : CExpr) :
    (rangeAt Γ ty h).map F = rangeAt Γ ty (F h) := by
  have hor : ∀ (es : List CExpr) (e : CExpr),
      F (es.foldl (boolOpT "Bool.Or") e) = (es.map F).foldl (boolOpT "Bool.Or") (F e) := by
    intro es; induction es with
    | nil => intro e; rfl
    | cons a es ih =>
      intro e
      simp only [List.foldl_cons, List.map_cons, ih]
      exact congrArg (List.foldl (boolOpT "Bool.Or") · _) (h2 ..)
  have htag : ∀ ns, F (tagInT (.bvar Core.coreLoc 0) ns) = tagInT (.bvar Core.coreLoc 0) ns := by
    intro ns; cases ns with
    | nil => exact hc ..
    | cons n ns =>
      simp only [tagInT, List.map_cons, hor, List.map_map]
      congr 1
      · simp only [heq, tagOfT, apiCall, LExpr.mkApp, h1, hop, tagNameT, hb0]
      · apply List.map_congr_left; intro n _
        simp only [Function.comp_apply, heq, tagOfT, apiCall, LExpr.mkApp, h1, hop, tagNameT, hb0]
  have hb : ∀ n a b, F (boolOpT n a b) = boolOpT n (F a) (F b) := fun _ _ _ => h2 ..
  have hal : ∀ a b, F (allocatedT a b) = allocatedT (F a) (F b) := fun _ _ => h2 ..
  have hnull : ∀ t, F (isNullT t (.bvar Core.coreLoc 0)) = isNullT t (.bvar Core.coreLoc 0) :=
    fun _ => (h1 ..).trans (by rw [hb0]; rfl)
  have hval : ∀ t, F (nullableValueT t (.bvar Core.coreLoc 0)) =
      nullableValueT t (.bvar Core.coreLoc 0) := fun _ => (h1 ..).trans (by rw [hb0]; rfl)
  unfold rangeAt rangeWith
  split
  · rfl
  cases ty with
  | none => rfl
  | some t =>
  cases t with
  | ftvar => rfl
  | bitvec => rfl
  | tcons c args =>
    dsimp only
    split
    · simp only [Option.map_some, nullRangeT, hb, hnull, hal, hval]
    · split
      · cases predRange Γ c with
        | none => rfl
        | some q =>
          simp only [bind, Option.bind_some]
          cases hp : conPart q h with
          | none => rw [conPart_none hp]; rfl
          | some r =>
            obtain ⟨c', red, hok, rfl, hall⟩ := conPart_cases hp
            simp only [rangeOk, Bool.and_eq_true] at hok
            have hcF : F (conAt c' red h) = conAt c' red (F h) := by
              cases red
              · exact hg _ hok.1.1 hok.1.2 hok.2
              · exact happ _ _ hok.1.1 hok.1.2 hok.2
            rw [hall (F h)]
            simp only [Option.bind_some]
            split <;> simp only [Option.map_some, hb, hal, hb0, htag, hcF]
      · rfl

/-- A map as in `rangeAt_map` maps the guard of a body by the range of its binder
(`guardRangeAt`) through its heap and its body. -/
theorem guardRangeAt_map (Γ : UnorderedProgram) (ty : Option LMonoTy) (k : QuantifierKind)
    (h b : CExpr) : F (guardRangeAt Γ ty k h b) = guardRangeAt Γ ty k (F h) (F b) := by
  unfold guardRangeAt
  rw [← rangeAt_map F hop hc heq h1 h2 hb0 hg happ]
  cases rangeAt Γ ty h with
  | none => rfl
  | some g => cases k <;> exact h2 ..
end RangeMap

section RangeAll
variable (P : CExpr → Bool)
  (hop : ∀ m o ty, P (.op m o ty) = true)
  (hc : ∀ m c, P (.const m c) = true)
  (heq : ∀ m a b, P (.eq m a b) = (P a && P b))
  (h1 : ∀ m m' o ty a, P (.app m (.op m' o ty) a) = P a)
  (h2 : ∀ m m' m'' o ty a b, P (.app m (.app m' (.op m'' o ty) a) b) = (P a && P b))
  (hb0 : P (.bvar Core.coreLoc 0) = true)
  (hg : ∀ g : CExpr, g.closed = true → stampAbsFree g = true → LExpr.lcAt 1 g = true → P g = true)
  (happ : ∀ g a : CExpr, g.closed = true → stampAbsFree g = true → LExpr.lcAt 1 g = true →
    P (.app Core.coreLoc g a) = P a)
include hop hc heq h1 h2 hb0 hg happ

/-- A test of terms that holds of operators, constants, the bound variable of the binder and the
constraints of ranges, and of equations and operators applied to one or two arguments when it
holds of their arguments, holds of the range of a binder (`rangeAt`) when it holds of its heap. -/
theorem rangeAt_all (Γ : UnorderedProgram) (ty : Option LMonoTy) {h r : CExpr}
    (hh : P h = true) (hr : rangeAt Γ ty h = some r) : P r = true := by
  have hor : ∀ (es : List CExpr) (e : CExpr), P e = true → (∀ a ∈ es, P a = true) →
      P (es.foldl (boolOpT "Bool.Or") e) = true := by
    intro es; induction es with
    | nil => intro e he _; exact he
    | cons a es ih =>
      intro e he ha
      exact ih _ ((h2 ..).trans (by simp [he, ha a (.head _)])) fun x hx => ha x (.tail _ hx)
  have heqt : ∀ n, P (.eq Core.coreLoc (tagOfT (.bvar Core.coreLoc 0)) (tagNameT n)) = true :=
    fun n => (heq ..).trans (by
      rw [show P (tagOfT (.bvar Core.coreLoc 0)) = P (.bvar Core.coreLoc 0) from h1 ..,
        show P (tagNameT n : CExpr) = true from hop ..]
      simp [hb0])
  have htag : ∀ ns, P (tagInT (.bvar Core.coreLoc 0) ns) = true := by
    intro ns; cases ns with
    | nil => exact hc ..
    | cons n ns =>
      simp only [tagInT, List.map_cons]
      exact hor _ _ (heqt n) fun a ha => by
        obtain ⟨n', -, rfl⟩ := List.mem_map.1 ha; exact heqt n'
  have hal : P (allocatedT h (.bvar Core.coreLoc 0)) = true := (h2 ..).trans (by simp [hh, hb0])
  have hn1 : ∀ t, P (isNullT t (.bvar Core.coreLoc 0)) = true := fun _ => (h1 ..).trans hb0
  have hv1 : ∀ t, P (nullableValueT t (.bvar Core.coreLoc 0)) = true := fun _ => (h1 ..).trans hb0
  have hcr : ∀ ns, P (boolOpT "Bool.And" (allocatedT h (.bvar Core.coreLoc 0))
      (tagInT (.bvar Core.coreLoc 0) ns)) = true := fun ns => (h2 ..).trans (by simp [hal, htag])
  unfold rangeAt rangeWith at hr
  split at hr
  · cases hr
  split at hr
  · dsimp only at hr
    split at hr
    · simp only [Option.some.injEq] at hr
      subst hr
      refine (h2 ..).trans ?_
      simp only [Bool.and_eq_true]
      exact ⟨hn1 _, (h2 ..).trans (by simp [hh, hv1])⟩
    · split at hr
      · simp only [bind, Option.bind_eq_some_iff] at hr
        obtain ⟨q, -, g', hp, hr⟩ := hr
        obtain ⟨c', red, hok, rfl, -⟩ := conPart_cases hp
        simp only [rangeOk, Bool.and_eq_true] at hok
        have hgq : P (conAt c' red h) = true := by
          cases red
          · exact hg _ hok.1.1 hok.1.2 hok.2
          · exact (happ _ _ hok.1.1 hok.1.2 hok.2).trans hh
        split at hr <;> simp only [Option.some.injEq] at hr <;> subst hr
        · exact (h2 ..).trans (by simp [hcr, hgq])
        · exact hgq
      · cases hr
  · cases hr

/-- A test as in `rangeAt_all` holds of a body guarded by the range of its binder
(`guardRangeAt`) when it holds of its heap and its body. -/
theorem guardRangeAt_all (Γ : UnorderedProgram) (ty : Option LMonoTy) (k : QuantifierKind)
    {h b : CExpr} (hh : P h = true) (hb : P b = true) : P (guardRangeAt Γ ty k h b) = true := by
  unfold guardRangeAt
  cases hr : rangeAt Γ ty h with
  | none => exact hb
  | some g =>
    have := rangeAt_all P hop hc heq h1 h2 hb0 hg happ Γ ty hh hr
    cases k <;> exact (h2 ..).trans (by simp [this, hb])
end RangeAll

/-- Substitution at an index `j` keeps a term whose loose bound variables are below `k ≤ j`. -/
theorem betaReduceK_of_lcAt (sb : Core.ExpressionMetadata → CExpr) :
    ∀ (g : CExpr) (k j : Nat), LExpr.lcAt k g = true → k ≤ j → LExpr.betaReduceK j sb g = g
  | .const .., _, _, _, _ | .op .., _, _, _, _ => by simp
  | .bvar m i, k, j, h, hk => by
    simp only [LExpr.lcAt, decide_eq_true_eq] at h
    simp [show i ≠ j by omega, show ¬ j < i by omega]
  | .read .., _, _, _, _ => by simp
  | .abs m n ty b, k, j, h, hk => by
    simp only [LExpr.lcAt] at h
    simp [betaReduceK_of_lcAt sb b (k + 1) (j + 1) h (by omega)]
  | .quant m q n ty tr b, k, j, h, hk => by
    simp only [LExpr.lcAt, Bool.and_eq_true] at h
    simp [betaReduceK_of_lcAt sb tr (k + 1) (j + 1) h.1 (by omega),
      betaReduceK_of_lcAt sb b (k + 1) (j + 1) h.2 (by omega)]
  | .app m f a, k, j, h, hk => by
    simp only [LExpr.lcAt, Bool.and_eq_true] at h
    simp [betaReduceK_of_lcAt sb f k j h.1 hk, betaReduceK_of_lcAt sb a k j h.2 hk]
  | .ite m c t e, k, j, h, hk => by
    simp only [LExpr.lcAt, Bool.and_eq_true] at h
    simp [betaReduceK_of_lcAt sb c k j h.1.1 hk,
      betaReduceK_of_lcAt sb t k j h.1.2 hk, betaReduceK_of_lcAt sb e k j h.2 hk]
  | .eq m a b, k, j, h, hk => by
    simp only [LExpr.lcAt, Bool.and_eq_true] at h
    simp [betaReduceK_of_lcAt sb a k j h.1 hk, betaReduceK_of_lcAt sb b k j h.2 hk]

/-! ## Contracting the monad's redex: the substitution lemma -/

/-- The index of a bound variable of the expression under `d` binders of the expression. -/
private theorem bIdx_rep (d : Nat) (c : List Bool) (i : Nat) :
    bIdx (List.replicate d true ++ c) i = if i < d then i else d + bIdx c (i - d) := by
  induction d generalizing i with
  | zero => simp
  | succ d ih => cases i <;> simp [List.replicate_succ, bIdx, ih] <;> split <;> omega

/-- The innermost pair's stamp binder under `d` binders of the expression. -/
private theorem sIdx_rep (d : Nat) (c : List Bool) :
    sIdx (List.replicate d true ++ c) = (sIdx c).map (· + d) := by
  induction d with
  | zero => simp
  | succ d ih => simp [List.replicate_succ, sIdx, ih, Function.comp_def, Nat.add_assoc]

/-- A stamp literal is closed: lifting keeps it. -/
@[simp] private theorem liftBVars_stampLit (n : Nat) (t : StateLabel) :
    LExpr.liftBVars n (stampLit t) 0 = stampLit t := by
  cases t <;> simp [stampLit, LExpr.liftBVars]

/-- A stamp literal is closed: substitution keeps it. -/
@[simp] private theorem betaReduceK_stampLit (k : Nat) (s : Core.ExpressionMetadata → CExpr)
    (t : StateLabel) : LExpr.betaReduceK k s (stampLit t) = stampLit t := by
  cases t <;> simp [stampLit]

/-- The contraction of the monad's redex `(λ h s. b) (heapAt c) t` under `d` binders of the
expression. -/
private def sub (t : StateLabel) (c : List Bool) (d : Nat) (e : CExpr) : CExpr :=
  LExpr.betaReduceK d (fun _ => stampLit t) (LExpr.betaReduceK (d + 1) (fun _ => heapAt c) e)

section
variable (t : StateLabel) (c : List Bool) (d : Nat) (m : Core.ExpressionMetadata)

/-- `sub` on an application. -/
@[simp] private theorem sub_app (a b : CExpr) :
    sub t c d (.app m a b) = .app m (sub t c d a) (sub t c d b) := by simp [sub]

/-- `sub` under an abstraction. -/
@[simp] private theorem sub_abs (n ty) (b : CExpr) :
    sub t c d (.abs m n ty b) = .abs m n ty (sub t c (d + 1) b) := by simp [sub]

/-- `sub` under a quantifier. -/
@[simp] private theorem sub_quant (k n ty) (tr b : CExpr) :
    sub t c d (.quant m k n ty tr b) =
      .quant m k n ty (sub t c (d + 1) tr) (sub t c (d + 1) b) := by
  simp [sub]

/-- `sub` on a conditional. -/
@[simp] private theorem sub_ite (a b e : CExpr) :
    sub t c d (.ite m a b e) = .ite m (sub t c d a) (sub t c d b) (sub t c d e) := by simp [sub]

/-- `sub` on an equation. -/
@[simp] private theorem sub_eq (a b : CExpr) :
    sub t c d (.eq m a b) = .eq m (sub t c d a) (sub t c d b) := by simp [sub]

/-- `sub` keeps a constant. -/
@[simp] private theorem sub_const (k) : sub t c d (.const m k) = .const m k := by simp [sub]

/-- `sub` keeps an operator. -/
@[simp] private theorem sub_op (o ty) : sub t c d (.op m o ty) = .op m o ty := by simp [sub]

/-- `sub` maps the guard of a quantifier body through its parts. -/
private theorem sub_guardObj (Γ : UnorderedProgram) (ty : Option LMonoTy) (k : QuantifierKind)
    (h o b : CExpr) :
    sub t c d (guardObj Γ ty k h o b) = guardObj Γ ty k (sub t c d h) (sub t c d o) (sub t c d b) :=
  guardObj_map (sub t c d) (by simp [sub]) (by simp [sub]) (by simp [sub]) (by simp [sub])
    (by simp [sub]) Γ ty k h o b

/-- `sub` under the binder of a quantifier maps the guard of its body by the range of its binder
through the heap and the body: a range has no loose bound variable but the binder's. -/
private theorem sub_guardRangeAt (Γ : UnorderedProgram) (ty : Option LMonoTy) (k : QuantifierKind)
    (h b : CExpr) :
    sub t c (d + 1) (guardRangeAt Γ ty k h b) =
      guardRangeAt Γ ty k (sub t c (d + 1) h) (sub t c (d + 1) b) :=
  guardRangeAt_map (sub t c (d + 1)) (by simp [sub]) (by simp [sub]) (by simp [sub])
    (by simp [sub]) (by simp [sub]) (by simp [sub])
    (fun g _ _ hl => by
      simp only [sub, betaReduceK_of_lcAt _ g 1 (d + 1 + 1) hl (by omega),
        betaReduceK_of_lcAt _ g 1 (d + 1) hl (by omega)])
    (fun g a _ _ hl => by
      simp only [sub, LExpr.betaReduceK, betaReduceK_of_lcAt _ g 1 (d + 1 + 1) hl (by omega),
        betaReduceK_of_lcAt _ g 1 (d + 1) hl (by omega)]) Γ ty k h b

/-- `sub` keeps a free variable. -/
@[simp] private theorem sub_read (x ty) : sub t c d (.read m x ty) = .read m x ty := by simp [sub]

/-- `sub` keeps a stamp literal. -/
@[simp] private theorem sub_stampLit (t' : StateLabel) : sub t c d (stampLit t') = stampLit t' := by
  simp [sub]

/-- `sub` on an application to arguments. -/
@[simp] private theorem sub_mkApp (f : CExpr) (as : List CExpr) :
    sub t c d (LExpr.mkApp m f as) = LExpr.mkApp m (sub t c d f) (as.map (sub t c d)) := by
  induction as generalizing f <;> simp [LExpr.mkApp, *]

/-- The heap binder of the contracted pair becomes the heap function of the outer context. -/
private theorem sub_heapAt :
    sub t c d (heapAt (List.replicate d true ++ false :: c)) =
      heapAt (List.replicate d true ++ c) := by
  simp only [heapAt, sIdx_rep, sIdx]
  cases h : sIdx c with
  | none => simp [sub, heapAt, h, hatHeap, LExpr.liftBVars]
  | some i =>
    simp [sub, heapAt, h, LExpr.liftBVars, show i + 1 + (d + 1) ≠ d by omega,
      show d < i + 1 + (d + 1) by omega]; congr 1; omega

/-- The stamp binder of the contracted pair becomes the literal `t`. -/
private theorem sub_stampAt (st) :
    sub t c d (stampAt (List.replicate d true ++ false :: c) st) =
      stampAt (List.replicate d true ++ c) (st.or (some t)) := by
  have : ¬ d + 1 < d := by omega
  cases st <;> simp [sub, stampAt, sIdx_rep, sIdx, this]

/-- `sub` on a value at the ambient stamp. -/
@[simp] private theorem sub_atStamp (st x) :
    sub t c d (atStamp (List.replicate d true ++ false :: c) st x) =
      atStamp (List.replicate d true ++ c) (st.or (some t)) (sub t c d x) := by
  simp [atStamp, sub_stampAt]

/-- `sub` re-indexes a bound variable of the expression to the outer context. -/
private theorem sub_bIdx (i) :
    sub t c d (.bvar m (bIdx (List.replicate d true ++ false :: c) i)) =
      .bvar m (bIdx (List.replicate d true ++ c) i) := by
  simp only [bIdx_rep, bIdx]
  split
  · simp [sub, show i ≠ d + 1 by omega, show ¬ d + 1 < i by omega, show i ≠ d by omega,
      show ¬ d < i by omega]
  · simp [sub]
end

mutual
/-- **Contracting the monad's redex is elaboration at its stamp.** The contraction of the
innermost pair of the context `false :: c`, under `d` binders of the expression, applied to the
heap function of `c` and the stamp `t`, elaborates the expression in `c` at the stamp `t` when it
has no ambient literal stamp. -/
private theorem LocExpr.sub_elabC (Γ isMut t c) :
    ∀ (e : LocExpr) (d : Nat) (st : Option StateLabel),
    sub t c d (LocExpr.elabC Γ isMut false e (List.replicate d true ++ false :: c) st) =
      LocExpr.elabC Γ isMut false e (List.replicate d true ++ c) (st.or (some t))
  | .const _ _, _, _ => by simp [LocExpr.elabC]
  | .op _ o _, d, st => by
    simp only [LocExpr.elabC]; split <;> simp [sub_heapAt, Function.comp_def]
  | .bvar _ _, _, _ => by simp [LocExpr.elabC, sub_bIdx]
  | .read m l ty, d, st => by
    simp only [LocExpr.elabC]; exact Location.sub_elabC Γ isMut t c m ty l d st
  | .abs _ _ _ e, d, st => by
    have := LocExpr.sub_elabC Γ isMut t c e (d + 1) st
    simp only [List.replicate_succ, List.cons_append] at this; simp [LocExpr.elabC, this]
  | .quant m _ _ _ tr e, d, st => by
    have h1 := LocExpr.sub_elabC Γ isMut t c tr (d + 1) st
    have h2 := LocExpr.sub_elabC Γ isMut t c e (d + 1) st
    have h3 := sub_atStamp t c (d + 1) st (heapAt (List.replicate (d + 1) true ++ false :: c))
    have h4 := sub_bIdx t c (d + 1) m 0
    rw [sub_heapAt] at h3
    simp only [List.replicate_succ, List.cons_append, bIdx] at h1 h2 h3 h4
    simp [LocExpr.elabC, h1, h2, sub_guardObj, sub_guardRangeAt, h3, h4]
  | .app _ f e, d, st => by
    simp [LocExpr.elabC, LocExpr.sub_elabC Γ isMut t c f d st,
      LocExpr.sub_elabC Γ isMut t c e d st]
  | .ite _ a b e, d, st => by
    simp [LocExpr.elabC, LocExpr.sub_elabC Γ isMut t c a d st,
      LocExpr.sub_elabC Γ isMut t c b d st, LocExpr.sub_elabC Γ isMut t c e d st]
  | .eq _ a b, d, st => by
    simp [LocExpr.elabC, LocExpr.sub_elabC Γ isMut t c a d st,
      LocExpr.sub_elabC Γ isMut t c b d st]
/-- The contraction of the monad's redex on the read of a location, as `LocExpr.sub_elabC`. -/
private theorem Location.sub_elabC (Γ isMut t c m ty) :
    ∀ (l : Location) (d : Nat) (st : Option StateLabel),
    sub t c d (Location.elabC Γ isMut false m ty l (List.replicate d true ++ false :: c) st) =
      Location.elabC Γ isMut false m ty l (List.replicate d true ++ c) (st.or (some t))
  | .var x, d, st => by simp only [Location.elabC]; split <;> simp [sub_stampAt]
  | .field r f, d, st => by
    simp only [Location.elabC]
    split <;> simp [readT, apiCall, fieldConst, unsupportedTerm, sub_heapAt,
      LocExpr.sub_elabC Γ isMut t c r d st]
  | .elem a i, d, st => by
    simp only [Location.elabC]
    split <;> simp [elemAtT, selectT, readT, apiCall, elemsField, unsupportedTerm, sub_heapAt,
      LocExpr.sub_elabC Γ isMut t c a d st, LocExpr.sub_elabC Γ isMut t c i d st]
  | .stateAt e t', d, st => by
    simp only [Location.elabC, Bool.false_eq_true, ite_false]
    simpa using LocExpr.sub_elabC Γ isMut t c e d (some t')
end

/-! ## Terms without abstraction over `$Stamp` -/

section
variable (m : Core.ExpressionMetadata)

/-- An operator has no abstraction. -/
@[simp] theorem stampAbsFree_op (o ty) : stampAbsFree (.op m o ty) := rfl

/-- A free variable has no abstraction. -/
@[simp] theorem stampAbsFree_read (x ty) : stampAbsFree (.read m x ty) := rfl

/-- A constant has no abstraction. -/
@[simp] theorem stampAbsFree_const (k) : stampAbsFree (.const m k) := rfl

/-- A bound variable has no abstraction. -/
@[simp] theorem stampAbsFree_bvar (i) : stampAbsFree (.bvar m i) := rfl
end

/-- An application to arguments has no abstraction over `$Stamp` when no part has one. -/
@[simp] theorem stampAbsFree_mkApp (m : Core.ExpressionMetadata) (f : CExpr) (as : List CExpr) :
    stampAbsFree (LExpr.mkApp m f as) = (stampAbsFree f && as.all stampAbsFree) := by
  induction as generalizing f <;> simp [LExpr.mkApp, stampAbsFree, *, Bool.and_assoc]

/-- A stamp literal has no abstraction. -/
@[simp] theorem stampAbsFree_stampLit (t : StateLabel) : stampAbsFree (stampLit t) := by
  cases t <;> rfl

/-- The heap function of a context has no abstraction. -/
@[simp] theorem stampAbsFree_heapAt (c : List Bool) : stampAbsFree (heapAt c) := by
  unfold heapAt; split <;> rfl

/-- The ambient stamp has no abstraction. -/
@[simp] theorem stampAbsFree_stampAt (c : List Bool) (st : Option StateLabel) :
    stampAbsFree (stampAt c st) := by
  unfold stampAt; split <;> (try split) <;> simp [stampAbsFree]

/-- A value at the ambient stamp has no abstraction over `$Stamp` when the value has none. -/
@[simp] theorem stampAbsFree_atStamp (c : List Bool) (st : Option StateLabel) (x : CExpr) :
    stampAbsFree (atStamp c st x) = stampAbsFree x := by simp [atStamp, stampAbsFree]

/-- The guard of a quantifier body has no abstraction over `$Stamp` when its parts have none. -/
theorem stampAbsFree_guardObj (Γ : UnorderedProgram) (ty : Option LMonoTy) (k : QuantifierKind)
    {h o b : CExpr} (hh : stampAbsFree h) (ho : stampAbsFree o) (hb : stampAbsFree b) :
    stampAbsFree (guardObj Γ ty k h o b) :=
  guardObj_all stampAbsFree (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ _ => by simp [stampAbsFree]) (fun _ _ _ _ _ _ _ => by simp [stampAbsFree])
    Γ ty k hh ho hb

/-- A body guarded by the range of its binder (`guardRangeAt`) has no abstraction over `$Stamp`
when its heap and the body have none. -/
theorem stampAbsFree_guardRangeAt (Γ : UnorderedProgram) (ty : Option LMonoTy) (k : QuantifierKind)
    {h b : CExpr} (hh : stampAbsFree h) (hb : stampAbsFree b) :
    stampAbsFree (guardRangeAt Γ ty k h b) :=
  guardRangeAt_all stampAbsFree (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ _ => by simp [stampAbsFree]) (fun _ _ _ _ _ _ _ => by simp [stampAbsFree]) rfl
    (fun _ _ h _ => h) (fun _ _ _ hs _ => by simp [stampAbsFree, hs]) Γ ty k hh hb

mutual
/-- The elaboration that builds no redex has no abstraction over `$Stamp`, for an expression
with no binder whose type erases to `$Stamp`. -/
theorem LocExpr.stampAbsFree_elabC (Γ isMut) :
    ∀ (e : LocExpr) (c : List Bool) (st : Option StateLabel),
    LocExpr.noStampBinder Γ e → stampAbsFree (LocExpr.elabC Γ isMut false e c st)
  | .const _ _, _, _, _ => rfl
  | .op _ o _, c, st, _ => by
    simp only [LocExpr.elabC]; split <;> simp [stampAbsFree]
  | .bvar _ _, _, _, _ => rfl
  | .read m l ty, c, st, h => Location.stampAbsFree_elabC Γ isMut m ty l c st h
  | .abs _ _ _ e, c, st, h => by
    simp only [LocExpr.noStampBinder, Bool.and_eq_true] at h
    simpa [LocExpr.elabC, stampAbsFree, LocExpr.stampAbsFree_elabC Γ isMut e _ st h.2] using h.1
  | .quant _ _ _ _ tr e, c, st, h => by
    simp only [LocExpr.noStampBinder, Bool.and_eq_true] at h
    simp only [LocExpr.elabC, stampAbsFree, LocExpr.stampAbsFree_elabC Γ isMut tr _ st h.1,
      Bool.true_and]
    exact stampAbsFree_guardObj Γ _ _ (by simp) rfl (stampAbsFree_guardRangeAt Γ _ _ (by simp)
      (LocExpr.stampAbsFree_elabC Γ isMut e _ st h.2))
  | .app _ f e, c, st, h => by
    simp only [LocExpr.noStampBinder, Bool.and_eq_true] at h
    simp [LocExpr.elabC, stampAbsFree, LocExpr.stampAbsFree_elabC Γ isMut f c st h.1,
      LocExpr.stampAbsFree_elabC Γ isMut e c st h.2]
  | .ite _ a b e, c, st, h => by
    simp only [LocExpr.noStampBinder, Bool.and_eq_true] at h
    simp [LocExpr.elabC, stampAbsFree, LocExpr.stampAbsFree_elabC Γ isMut a c st h.1.1,
      LocExpr.stampAbsFree_elabC Γ isMut b c st h.1.2,
      LocExpr.stampAbsFree_elabC Γ isMut e c st h.2]
  | .eq _ a b, c, st, h => by
    simp only [LocExpr.noStampBinder, Bool.and_eq_true] at h
    simp [LocExpr.elabC, stampAbsFree, LocExpr.stampAbsFree_elabC Γ isMut a c st h.1,
      LocExpr.stampAbsFree_elabC Γ isMut b c st h.2]
/-- The elaboration of a read that builds no redex has no abstraction over `$Stamp`, as
`LocExpr.stampAbsFree_elabC`. -/
theorem Location.stampAbsFree_elabC (Γ isMut m ty) : ∀ (l : Location) (c : List Bool)
    (st : Option StateLabel), Location.noStampBinder Γ l →
    stampAbsFree (Location.elabC Γ isMut false m ty l c st)
  | .var x, c, st, _ => by simp only [Location.elabC]; split <;> simp [stampAbsFree]
  | .field r f, c, st, h => by
    simp only [Location.elabC]
    split <;> simp [readT, apiCall, fieldConst, unsupportedTerm, stampAbsFree,
      LocExpr.stampAbsFree_elabC Γ isMut r c st h]
  | .elem a i, c, st, h => by
    simp only [Location.noStampBinder, Bool.and_eq_true] at h
    simp only [Location.elabC]
    split <;> simp [elemAtT, selectT, readT, apiCall, elemsField, unsupportedTerm, stampAbsFree,
      LocExpr.stampAbsFree_elabC Γ isMut a c st h.1, LocExpr.stampAbsFree_elabC Γ isMut i c st h.2]
  | .stateAt e t', c, st, h => LocExpr.stampAbsFree_elabC Γ isMut e c (some t') h
end

/-! ## The normal form -/

/-- An application whose function has no abstraction over `$Stamp` is no redex of the monad. -/
@[simp] theorem normApp_of (m : Core.ExpressionMetadata) (f b : CExpr) (h : stampAbsFree f) :
    normApp m f b = .app m f b := by
  unfold normApp; split
  · simp_all [stampAbsFree]
  · rfl

/-- A term with no abstraction over `$Stamp` is in normal form. -/
theorem norm_of : ∀ e : CExpr, stampAbsFree e → norm e = e
  | .app m f a, h => by
    simp only [stampAbsFree, Bool.and_eq_true] at h
    rw [norm, norm_of f h.1, norm_of a h.2, normApp_of _ _ _ h.1]
  | .abs m n ty b, h => by
    simp only [stampAbsFree, Bool.and_eq_true] at h; rw [norm, norm_of b h.2]
  | .quant m k n ty tr b, h => by
    simp only [stampAbsFree, Bool.and_eq_true] at h; rw [norm, norm_of tr h.1, norm_of b h.2]
  | .ite m c t e, h => by
    simp only [stampAbsFree, Bool.and_eq_true] at h
    rw [norm, norm_of c h.1.1, norm_of t h.1.2, norm_of e h.2]
  | .eq m a b, h => by
    simp only [stampAbsFree, Bool.and_eq_true] at h; rw [norm, norm_of a h.1, norm_of b h.2]
  | .const .. , _ | .op .., _ | .bvar .., _ | .read .., _ => rfl

section
variable (m : Core.ExpressionMetadata)

/-- The normal form of an operator. -/
@[simp] theorem norm_op (o ty) : norm (.op m o ty) = .op m o ty := rfl

/-- The normal form of a free variable. -/
@[simp] theorem norm_read (x ty) : norm (.read m x ty) = .read m x ty := rfl

/-- The normal form of a constant. -/
@[simp] theorem norm_const (k) : norm (.const m k) = .const m k := rfl

/-- The normal form of a bound variable. -/
@[simp] theorem norm_bvar (i) : norm (.bvar m i) = .bvar m i := rfl

/-- The normal form of an abstraction. -/
@[simp] theorem norm_abs (n ty b) : norm (.abs m n ty b) = .abs m n ty (norm b) := rfl

/-- The normal form of an application. -/
@[simp] theorem norm_app (f a : CExpr) :
    norm (.app m f a) = normApp m (norm f) (norm a) := rfl

variable (b : CExpr) (m' : Core.ExpressionMetadata)

/-- An operator applied is no redex. -/
@[simp] private theorem normApp_op (o ty) :
    normApp m (.op m' o ty) b = .app m (.op m' o ty) b := rfl

/-- An operator applied twice is no redex. -/
@[simp] private theorem normApp_app_op (o ty y) :
    normApp m (.app m' (.op m'' o ty) y) b = .app m (.app m' (.op m'' o ty) y) b := rfl

/-- An application applied twice is no redex. -/
@[simp] private theorem normApp_app_app (f x y : CExpr) :
    normApp m (.app m' (.app m'' f x) y) b = .app m (.app m' (.app m'' f x) y) b := rfl

/-- Normalization maps the guard of a quantifier body through its parts. -/
private theorem norm_guardObj (Γ : UnorderedProgram) (ty : Option LMonoTy) (k : QuantifierKind)
    (h o b : CExpr) :
    norm (guardObj Γ ty k h o b) = guardObj Γ ty k (norm h) (norm o) (norm b) :=
  guardObj_map norm (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) Γ ty k h o b

/-- Normalization maps the guard of a body by the range of its binder through its parts. -/
private theorem norm_guardRangeAt (Γ : UnorderedProgram) (ty : Option LMonoTy) (k : QuantifierKind)
    (h b : CExpr) :
    norm (guardRangeAt Γ ty k h b) = guardRangeAt Γ ty k (norm h) (norm b) :=
  guardRangeAt_map norm (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) rfl (fun g _ hs _ => norm_of g hs)
    (fun g _ _ hs _ => by rw [norm, norm_of g hs, normApp_of _ _ _ hs]) Γ ty k h b

/-- A value at the ambient stamp is in normal form when the value has no abstraction. -/
@[simp] private theorem norm_atStamp (c st x) (h : stampAbsFree x) :
    norm (atStamp c st x) = atStamp c st x := norm_of _ (by simpa using h)
end

mutual
/-- **The normal form of the elaboration is the elaboration that builds no redex**, for an
expression with no binder whose type erases to `$Stamp`. -/
theorem LocExpr.norm_elabC (Γ isMut) : ∀ (e : LocExpr) (c : List Bool) (st : Option StateLabel),
    LocExpr.noStampBinder Γ e →
    norm (LocExpr.elabC Γ isMut true e c st) = LocExpr.elabC Γ isMut false e c st
  | .const _ _, _, _, _ => rfl
  | .op m o ty, c, st, h => norm_of _ (LocExpr.stampAbsFree_elabC Γ isMut (.op m o ty) c st h)
  | .bvar _ _, _, _, _ => rfl
  | .read m l ty, c, st, h => Location.norm_elabC Γ isMut m ty l c st h
  | .abs _ _ _ e, c, st, h => by
    simp only [LocExpr.noStampBinder, Bool.and_eq_true] at h
    simp [LocExpr.elabC, LocExpr.norm_elabC Γ isMut e _ st h.2]
  | .quant _ _ _ _ tr e, c, st, h => by
    simp only [LocExpr.noStampBinder, Bool.and_eq_true] at h
    simp [LocExpr.elabC, norm, norm_guardObj, norm_guardRangeAt,
      LocExpr.norm_elabC Γ isMut tr _ st h.1, LocExpr.norm_elabC Γ isMut e _ st h.2]
  | .app _ f e, c, st, h => by
    simp only [LocExpr.noStampBinder, Bool.and_eq_true] at h
    simp [LocExpr.elabC, LocExpr.norm_elabC Γ isMut f c st h.1,
      LocExpr.norm_elabC Γ isMut e c st h.2, LocExpr.stampAbsFree_elabC Γ isMut f c st h.1]
  | .ite _ a b e, c, st, h => by
    simp only [LocExpr.noStampBinder, Bool.and_eq_true] at h
    simp [LocExpr.elabC, norm, LocExpr.norm_elabC Γ isMut a c st h.1.1,
      LocExpr.norm_elabC Γ isMut b c st h.1.2, LocExpr.norm_elabC Γ isMut e c st h.2]
  | .eq _ a b, c, st, h => by
    simp only [LocExpr.noStampBinder, Bool.and_eq_true] at h
    simp [LocExpr.elabC, norm, LocExpr.norm_elabC Γ isMut a c st h.1,
      LocExpr.norm_elabC Γ isMut b c st h.2]
/-- The normal form of the elaboration of a read, as `LocExpr.norm_elabC`. -/
theorem Location.norm_elabC (Γ isMut m ty) : ∀ (l : Location) (c : List Bool)
    (st : Option StateLabel), Location.noStampBinder Γ l →
    norm (Location.elabC Γ isMut true m ty l c st) = Location.elabC Γ isMut false m ty l c st
  | .var x, c, st, h => norm_of _ (Location.stampAbsFree_elabC Γ isMut m ty (.var x) c st h)
  | .field r f, c, st, h => by
    simp only [Location.elabC]
    split <;> simp [readT, apiCall, fieldConst, unsupportedTerm, LExpr.mkApp,
      LocExpr.norm_elabC Γ isMut r c st h]
  | .elem a i, c, st, h => by
    simp only [Location.noStampBinder, Bool.and_eq_true] at h
    simp only [Location.elabC]
    split <;> simp [elemAtT, selectT, readT, apiCall, elemsField, unsupportedTerm, LExpr.mkApp,
      LocExpr.norm_elabC Γ isMut a c st h.1, LocExpr.norm_elabC Γ isMut i c st h.2,
      LocExpr.stampAbsFree_elabC Γ isMut a c st h.1]
  | .stateAt e t', c, st, h => by
    have ih := LocExpr.norm_elabC Γ isMut e (false :: c) none h
    simp only [Location.elabC, ite_true, norm_app, norm_abs, ih, norm_of _ (stampAbsFree_heapAt c),
      norm_of _ (stampAbsFree_stampLit t')]
    simpa [normApp, contract, sub] using LocExpr.sub_elabC Γ isMut t' c e 0 none
end

mutual
/-- The elaboration of a time-pure expression builds no redex. -/
theorem LocExpr.elabC_timePure (Γ isMut) :
    ∀ (e : LocExpr) (c : List Bool) (st : Option StateLabel),
    e.timePure → LocExpr.elabC Γ isMut true e c st = LocExpr.elabC Γ isMut false e c st
  | .const _ _, _, _, _ | .op .., _, _, _ | .bvar _ _, _, _, _ => rfl
  | .read m l ty, c, st, h => Location.elabC_timePure Γ isMut m ty l c st h
  | .abs _ _ _ e, c, st, h => by
    simp [LocExpr.elabC, LocExpr.elabC_timePure Γ isMut e _ st h]
  | .quant _ _ _ _ tr e, c, st, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at h
    simp [LocExpr.elabC, LocExpr.elabC_timePure Γ isMut tr _ st h.1,
      LocExpr.elabC_timePure Γ isMut e _ st h.2]
  | .app _ f e, c, st, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at h
    simp [LocExpr.elabC, LocExpr.elabC_timePure Γ isMut f c st h.1,
      LocExpr.elabC_timePure Γ isMut e c st h.2]
  | .ite _ a b e, c, st, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at h
    simp [LocExpr.elabC, LocExpr.elabC_timePure Γ isMut a c st h.1.1,
      LocExpr.elabC_timePure Γ isMut b c st h.1.2, LocExpr.elabC_timePure Γ isMut e c st h.2]
  | .eq _ a b, c, st, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at h
    simp [LocExpr.elabC, LocExpr.elabC_timePure Γ isMut a c st h.1,
      LocExpr.elabC_timePure Γ isMut b c st h.2]
/-- The elaboration of a time-pure read builds no redex. -/
theorem Location.elabC_timePure (Γ isMut m ty) : ∀ (l : Location) (c : List Bool)
    (st : Option StateLabel), l.timePure →
    Location.elabC Γ isMut true m ty l c st = Location.elabC Γ isMut false m ty l c st
  | .var _, _, _, _ => rfl
  | .field r f, c, st, h => by simp [Location.elabC, LocExpr.elabC_timePure Γ isMut r c st h]
  | .elem a i, c, st, h => by
    simp only [Location.timePure, Bool.and_eq_true] at h
    simp [Location.elabC, LocExpr.elabC_timePure Γ isMut a c st h.1,
      LocExpr.elabC_timePure Γ isMut i c st h.2]
end

/-- **The normal form of an annotation** is its elaboration at the stamp `current` that builds
no redex. -/
theorem norm_elabAnnot (Γ : UnorderedProgram) (isMut : Core.CoreIdent → Bool) (e : LocExpr)
    (h : LocExpr.noStampBinder Γ e) :
    norm (LocExpr.elabAnnot Γ isMut e) = LocExpr.elabC Γ isMut false e [] (some .current) := by
  simp only [LocExpr.elabAnnot, LocExpr.elabM, norm_app, norm_abs,
    LocExpr.norm_elabC Γ isMut e _ none h, norm_of _ (stampAbsFree_stampLit _), hatHeap, norm_read]
  simpa [normApp, contract, sub, heapAt, sIdx, hatHeap] using
    LocExpr.sub_elabC Γ isMut .current [] e 0 none

/-- **The normal form of an annotation has no abstraction over `$Stamp`.** -/
theorem stampAbsFree_norm_elabAnnot (Γ : UnorderedProgram) (isMut : Core.CoreIdent → Bool)
    (e : LocExpr) (h : LocExpr.noStampBinder Γ e) :
    stampAbsFree (norm (LocExpr.elabAnnot Γ isMut e)) := by
  rw [norm_elabAnnot Γ isMut e h]; exact LocExpr.stampAbsFree_elabC Γ isMut e _ _ h

/-! ## Normalization keeps the denotation -/

/-- The normal form of a quantifier. -/
theorem norm_quant (m : Core.ExpressionMetadata) (k n ty) (tr b : CExpr) :
    norm (.quant m k n ty tr b) = .quant m k n ty (norm tr) (norm b) := rfl
/-- The normal form of a conditional. -/
theorem norm_ite (m : Core.ExpressionMetadata) (c t e : CExpr) :
    norm (.ite m c t e) = .ite m (norm c) (norm t) (norm e) := rfl
/-- The normal form of an equation. -/
theorem norm_eq (m : Core.ExpressionMetadata) (a b : CExpr) :
    norm (.eq m a b) = .eq m (norm a) (norm b) := rfl

/-- The arrow type constructor is injective. -/
private theorem arrow_inj {a b c d : LMonoTy} (h : LMonoTy.arrow a b = LMonoTy.arrow c d) :
    a = c ∧ b = d := by simpa [LMonoTy.arrow] using h

/-- An application is either a redex of the monad, contracted, or kept. -/
private theorem normApp_cases (m : Core.ExpressionMetadata) (F b : CExpr) :
    (∃ m1 m2 n2 ty2 m3 n3 body a,
      F = .app m1 (.abs m2 n2 ty2 (.abs m3 n3 (some stampTy) body)) a ∧
        normApp m F b = contract a b body) ∨ normApp m F b = .app m F b := by
  unfold normApp; split
  · split
    · subst_vars; exact .inl ⟨_, _, _, _, _, _, _, _, rfl, rfl⟩
    · exact .inr rfl
  · exact .inr rfl

/-- The contraction of a well-typed redex of the monad is well typed. -/
private theorem HasTypeA_contract {Δ : List LMonoTy} {α β τ : LMonoTy} {a t body : CExpr}
    (ha : a.HasTypeA Δ β) (ht : t.HasTypeA Δ α) (hb : body.HasTypeA (α :: β :: Δ) τ) :
    (contract a t body).HasTypeA Δ τ :=
  LExpr.HasTypeA_betaReduceK (T := Core.CoreLParams) (fun _ => ht)
    (LExpr.HasTypeA_betaReduceK (T := Core.CoreLParams) (fun _ => ha) hb [α] rfl) [] rfl

/-- **Normalization keeps the annotated type.** -/
theorem HasTypeA_norm : ∀ (e : CExpr) {Δ : List LMonoTy} {τ : LMonoTy},
    e.HasTypeA Δ τ → (norm e).HasTypeA Δ τ
  | .const .., _, _, h | .op .., _, _, h | .bvar .., _, _, h | .read .., _, _, h => h
  | .abs m n ty b, Δ, τ, h => by
    cases ty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h) (by simp)
    | some aty =>
      obtain ⟨rty, rfl, hb⟩ := HasTypeA.abs_inv h
      exact .abs (HasTypeA_norm b hb)
  | .quant m k n ty tr b, Δ, τ, h => by
    cases ty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h) (by simp)
    | some qty =>
      obtain ⟨_, rfl, htr, hb⟩ := HasTypeA.quant_inv h
      exact .quant (HasTypeA_norm tr htr) (HasTypeA_norm b hb)
  | .ite m c t e, Δ, τ, h => by
    obtain ⟨hc, ht, he⟩ := HasTypeA.ite_inv h
    exact .ite (HasTypeA_norm c hc) (HasTypeA_norm t ht) (HasTypeA_norm e he)
  | .eq m a b, Δ, τ, h => by
    obtain ⟨ty, rfl, ha, hb⟩ := HasTypeA.eq_inv h
    exact .eq (HasTypeA_norm a ha) (HasTypeA_norm b hb)
  | .app m f a, Δ, τ, h => by
    obtain ⟨aty, hf, ha⟩ := HasTypeA.app_inv h
    have hf' := HasTypeA_norm f hf
    have ha' := HasTypeA_norm a ha
    show (normApp m (norm f) (norm a)).HasTypeA Δ τ
    generalize norm f = F at hf'
    rcases normApp_cases m F (norm a) with ⟨m1, m2, n2, ty2, m3, n3, body, a0, rfl, hn⟩ | hn
    · rw [hn]
      obtain ⟨β, hab, ha0⟩ := HasTypeA.app_inv hf'
      cases ty2 with
      | none => exact absurd (LExpr.HasTypeA_to_typeCheck hab) (by simp)
      | some β' =>
        obtain ⟨r1, he1, hi⟩ := HasTypeA.abs_inv hab
        obtain ⟨r2, he2, hbody⟩ := HasTypeA.abs_inv hi
        obtain ⟨rfl, rfl⟩ := arrow_inj he1
        obtain ⟨rfl, rfl⟩ := arrow_inj he2
        exact HasTypeA_contract ha0 ha' hbody
    · rw [hn]; exact .app hf' ha'

section
variable (tc : TyConstrInterp) (op : OpInterp tc) (fv : FreeVarVal Core.CoreLParams tc)
  (vt : TyVarVal)

/-- The contraction of the monad's redex `(λ h s. b) a t` denotes `b` with `t` and `a` for its two
innermost bound variables. -/
private theorem denote_contract {Δ : List LMonoTy} (bv : BVarVal tc vt Δ) {α β τ : LMonoTy}
    {a t body : CExpr} (ha : a.HasTypeA Δ β) (ht : t.HasTypeA Δ α)
    (hb : body.HasTypeA (α :: β :: Δ) τ) (hc : (contract a t body).HasTypeA Δ τ) :
    LExpr.denote tc op fv vt bv (contract a t body) τ hc =
      LExpr.denote tc op fv vt (.cons (LExpr.denote tc op fv vt bv t α ht)
        (.cons (LExpr.denote tc op fv vt bv a β ha) bv)) body τ hb := by
  have h1 := LExpr.HasTypeA_betaReduceK (T := Core.CoreLParams) (fun _ => ha) hb [α] rfl
  exact (denote_betaReduceK tc op fv vt bv (s := fun _ => t) (fun _ => ht) (fun _ => rfl) _ .nil
    h1 hc).trans (denote_betaReduceK tc op fv vt bv (s := fun _ => a) (fun _ => ha) (fun _ => rfl)
      body (.cons (LExpr.denote tc op fv vt bv t α ht) .nil) hb h1)

/-- **Normalization keeps the denotation**, in any context of bound variables: the contraction of
the monad's redexes is beta reduction, which Lambda's denotation validates. -/
theorem denote_norm : ∀ (e : CExpr) {Δ : List LMonoTy} (bv : BVarVal tc vt Δ) {τ : LMonoTy}
    (h : e.HasTypeA Δ τ) (h' : (norm e).HasTypeA Δ τ),
    LExpr.denote tc op fv vt bv (norm e) τ h' = LExpr.denote tc op fv vt bv e τ h
  | .const .., _, _, _, _, _ | .op .., _, _, _, _, _ | .bvar .., _, _, _, _, _
  | .read .., _, _, _, _, _ => rfl
  | .abs m n ty b, Δ, bv, τ, h, h' => by
    cases ty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h) (by simp)
    | some aty =>
      obtain ⟨rty, rfl, hb⟩ := HasTypeA.abs_inv h
      rw [denote_eqE tc op fv vt bv (norm_abs m n _ b) h' (.abs (HasTypeA_norm b hb)),
        denote_abs _ (HasTypeA_norm b hb), denote_abs _ hb]
      funext x
      exact denote_norm b _ hb _
  | .quant m k n ty tr b, Δ, bv, τ, h, h' => by
    cases ty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h) (by simp)
    | some qty =>
      obtain ⟨_, rfl, htr, hb⟩ := HasTypeA.quant_inv h
      rw [denote_eqE tc op fv vt bv (norm_quant m k n _ tr b) h'
        (.quant (HasTypeA_norm tr htr) (HasTypeA_norm b hb))]
      exact denote_quant_congr (HasTypeA_norm b hb) hb _ h fun x => denote_norm b _ hb _
  | .ite m c t f, Δ, bv, τ, h, h' => by
    obtain ⟨hc, ht, hf⟩ := HasTypeA.ite_inv h
    rw [denote_eqE tc op fv vt bv (norm_ite m c t f) h'
      (.ite (HasTypeA_norm c hc) (HasTypeA_norm t ht) (HasTypeA_norm f hf)),
      denote_ite _ (HasTypeA_norm c hc) (HasTypeA_norm t ht) (HasTypeA_norm f hf),
      denote_ite _ hc ht hf h, denote_norm c _ hc, denote_norm t _ ht, denote_norm f _ hf]
  | .eq m a b, Δ, bv, τ, h, h' => by
    obtain ⟨ty, rfl, ha, hb⟩ := HasTypeA.eq_inv h
    have ha' := HasTypeA_norm a ha
    have hb' := HasTypeA_norm b hb
    rw [denote_eqE tc op fv vt bv (norm_eq m a b) h' (.eq ha' hb')]
    by_cases heq : LExpr.denote tc op fv vt bv a ty ha = LExpr.denote tc op fv vt bv b ty hb
    · rw [denote_eq_true _ ha' hb' _ (by rw [denote_norm a _ ha, denote_norm b _ hb]; exact heq),
        denote_eq_true _ ha hb h heq]
    · rw [denote_eq_false _ ha' hb' _ (by rw [denote_norm a _ ha, denote_norm b _ hb]; exact heq),
        denote_eq_false _ ha hb h heq]
  | .app m f a, Δ, bv, τ, h, h' => by
    obtain ⟨aty, hf, ha⟩ := HasTypeA.app_inv h
    have hf' := HasTypeA_norm f hf
    have ha' := HasTypeA_norm a ha
    rw [denote_app _ hf ha h, ← denote_norm f bv hf hf', ← denote_norm a bv ha ha']
    have hk : norm (.app m f a) = normApp m (norm f) (norm a) := rfl
    generalize norm f = F at hf' hk
    generalize norm a = A at ha' hk
    rcases normApp_cases m F A with ⟨m1, m2, n2, ty2, m3, n3, body, a0, rfl, hn⟩ | hn
    · obtain ⟨β, hab, ha0⟩ := HasTypeA.app_inv hf'
      cases ty2 with
      | none => exact absurd (LExpr.HasTypeA_to_typeCheck hab) (by simp)
      | some β' =>
        obtain ⟨r1, he1, hi⟩ := HasTypeA.abs_inv hab
        obtain ⟨r2, he2, hbody⟩ := HasTypeA.abs_inv hi
        obtain ⟨rfl, rfl⟩ := arrow_inj he1
        obtain ⟨rfl, rfl⟩ := arrow_inj he2
        rw [denote_eqE tc op fv vt bv (hk.trans hn) h' (HasTypeA_contract ha0 ha' hbody),
          denote_contract tc op fv vt bv ha0 ha' hbody, denote_app _ hab ha0 hf',
          denote_abs _ hi hab]
        dsimp only
        rw [denote_abs _ hbody hi]
    · rw [denote_eqE tc op fv vt bv (hk.trans hn) h' (.app hf' ha'), denote_app _ hf' ha']
end

/-- Annotating the free variables commutes with the contraction. -/
private theorem annotateFvars_contract (ann : Identifier Unit → Option LMonoTy) (a t body : CExpr) :
    (contract a t body).annotateFvars ann =
      contract (a.annotateFvars ann) (t.annotateFvars ann) (body.annotateFvars ann) := by
  rw [contract, contract, annotateFvars_betaReduceK (T := Core.CoreLParams),
    annotateFvars_betaReduceK (T := Core.CoreLParams)]

/-- Annotating the free variables commutes with `normApp`. -/
private theorem annotateFvars_normApp (ann : Identifier Unit → Option LMonoTy)
    (m : Core.ExpressionMetadata) (F b : CExpr) :
    (normApp m F b).annotateFvars ann = normApp m (F.annotateFvars ann) (b.annotateFvars ann) := by
  cases F with
  | app m1 f' a' =>
    cases f' with
    | abs m2 n2 ty2 g =>
      cases g with
      | abs m3 n3 ty3 body =>
        cases ty3 with
        | some ts =>
          simp only [LExpr.annotateFvars_app, LExpr.annotateFvars_abs, normApp]
          split
          · exact annotateFvars_contract ..
          · simp
        | none => simp [normApp]
      | _ => simp [normApp]
    | _ => simp [normApp]
  | _ => simp [normApp]

/-- Annotating the free variables commutes with normalization. -/
theorem annotateFvars_norm (ann : Identifier Unit → Option LMonoTy) :
    ∀ e : CExpr, (norm e).annotateFvars ann = norm (e.annotateFvars ann)
  | .app m f a => by
    rw [norm_app, annotateFvars_normApp, annotateFvars_norm ann f, annotateFvars_norm ann a]
    simp
  | .abs m n ty b => by simp [annotateFvars_norm ann b]
  | .quant m k n ty tr b => by
    simp [norm_quant, annotateFvars_norm ann tr, annotateFvars_norm ann b]
  | .ite m c t e => by
    simp [norm_ite, annotateFvars_norm ann c, annotateFvars_norm ann t,
      annotateFvars_norm ann e]
  | .eq m a b => by
    simp [norm_eq, annotateFvars_norm ann a, annotateFvars_norm ann b]
  | .const .. | .op .. | .bvar .. => by simp
  | .read .. => by simp

/-- The contraction adds no free variable. -/
private theorem getVars_contract (a t body : CExpr) :
    LExpr.LExpr.getVars (contract a t body) ⊆
      LExpr.LExpr.getVars body ++ LExpr.LExpr.getVars a ++ LExpr.LExpr.getVars t := by
  intro x hx
  have h1 := LExpr.collectsLeaves_getVars.betaReduceK t (s := fun _ => t) (fun _ => by simp)
    (LExpr.betaReduceK 1 (fun _ => a) body) 0 hx
  have h2 := LExpr.collectsLeaves_getVars.betaReduceK a (s := fun _ => a) (fun _ => by simp) body 1
  simp only [List.mem_append] at h1 ⊢
  rcases h1 with h | h
  · exact .inl (List.mem_append.mp (h2 h))
  · exact .inr h

/-- Normalization adds no free variable. -/
theorem getVars_norm : ∀ e : CExpr, LExpr.LExpr.getVars (norm e) ⊆ LExpr.LExpr.getVars e
  | .app m f a => by
    rw [norm_app]
    rcases normApp_cases m (norm f) (norm a) with ⟨m1, m2, n2, ty2, m3, n3, body, a0, hF, hn⟩ | hn
    · rw [hn]; intro x hx
      have hf := getVars_norm f; have ha := getVars_norm a
      rw [hF] at hf
      simp only [LExpr.getVars_app, LExpr.getVars_abs] at hf ⊢
      rcases List.mem_append.mp (getVars_contract a0 (norm a) body hx) with h | h
      · exact List.mem_append.mpr (.inl (hf h))
      · exact List.mem_append.mpr (.inr (ha h))
    · rw [hn]; simp only [LExpr.getVars_app]
      exact List.append_subset_append (getVars_norm f) (getVars_norm a)
  | .abs m n ty b => by simpa using getVars_norm b
  | .quant m k n ty tr b => by
    simpa [norm_quant] using List.append_subset_append (getVars_norm tr) (getVars_norm b)
  | .ite m c t e => by
    simpa [norm_ite] using List.append_subset_append
      (List.append_subset_append (getVars_norm c) (getVars_norm t)) (getVars_norm e)
  | .eq m a b => by
    simpa [norm_eq] using List.append_subset_append (getVars_norm a) (getVars_norm b)
  | .const .. | .op .. | .bvar .. | .read .. => List.Subset.refl _

/-- **An elaborated term that evaluates keeps its value under normalization.** The converse fails,
as for beta reduction. -/
theorem denoteEval_norm {M : ModeledFactory Core.CoreLParams} {σ : ValStore Core.CoreLParams}
    {e : CExpr} {v : SemValue} (hv : e.denoteEval M σ = some v) :
    (norm e).denoteEval M σ = some v := by
  obtain ⟨hd, τ, hT, hg, rfl⟩ := (LExpr.denoteEval_eq_some_iff (T := Core.CoreLParams)).mp hv
  have hann := annotateFvars_norm σ.ann e
  have hT' : ((norm e).annotateFvars σ.ann).HasTypeA [] τ := hann ▸ HasTypeA_norm _ hT
  refine (LExpr.denoteEval_eq_some_iff (T := Core.CoreLParams)).mpr
    ⟨fun x hx => hd x (getVars_norm e hx), τ, hT', hg, ?_⟩
  unfold LExpr.denoteEvalResult
  congr 1
  letI := M.model.allInhabited
  exact ((denote_eqE _ _ _ _ _ hann hT' (HasTypeA_norm _ hT)).trans
    (denote_norm _ _ _ _ _ _ hT _)).symm

/-! ## Naming -/

/-- No variable of the context `replicate d true` is a pair's stamp binder. -/
private theorem sIdx_rep_nil (d : Nat) : sIdx (List.replicate d true) = none := by
  simpa [sIdx] using sIdx_rep d []

/-- The heap function of a context of binders of the expression only is `ĥ`. -/
private theorem heapAt_rep (d : Nat) : heapAt (List.replicate d true) = hatHeap := by
  simp [heapAt, sIdx_rep_nil]

/-- In a context of binders of the expression only, a bound variable keeps its index. -/
private theorem bIdx_rep_nil (d i : Nat) : bIdx (List.replicate d true) i = i := by
  have := bIdx_rep d [] i
  simp only [List.append_nil] at this; rw [this]; split <;> simp [bIdx]; omega

/-- A stamp literal decodes to its stamp. -/
theorem stampOf_stampLit (t : StateLabel) : stampOf? (stampLit t) = some t := by
  cases t <;> simp [stampLit, stampOf?, Strata.Str.StrOf.toLeanString?_ofLeanString]

/-- `F` is not the read of a variable. -/
private abbrev NotRead (F : CExpr) : Prop := ∀ m x a, F ≠ .read m x a

/-- An operator is not the read of a variable. -/
private theorem notRead_op (m : Core.ExpressionMetadata) (o ty) : NotRead (.op m o ty) := by
  intro _ _ _ h; cases h

/-- An application is not the read of a variable. -/
private theorem notRead_app (m : Core.ExpressionMetadata) (f a : CExpr) :
    NotRead (.app m f a) := by
  intro _ _ _ h; cases h

/-- Naming an operator. -/
@[simp] theorem name_op (m : Core.ExpressionMetadata) (o ty) : name (.op m o ty) = .op m o ty :=
  rfl

/-- Naming an application whose function is not the read of a variable names its parts. -/
private theorem name_app_of (m : Core.ExpressionMetadata) (F a : CExpr) (h : NotRead F) :
    name (.app m F a) = .app m (name F) (name a) := by
  cases F <;> first | rfl | exact absurd rfl (h _ _ _)

/-- An application to arguments of a function that is not the read of a variable is not one. -/
private theorem mkApp_notRead (m : Core.ExpressionMetadata) (as : List CExpr) :
    ∀ F : CExpr, NotRead F → NotRead (LExpr.mkApp m F as) := by
  induction as with
  | nil => exact fun _ h => h
  | cons a rest ih => exact fun F _ => ih _ nofun

/-- Naming an application to arguments of a function that is not the read of a variable. -/
private theorem name_mkApp (m : Core.ExpressionMetadata) (as : List CExpr) :
    ∀ F : CExpr, NotRead F → name (LExpr.mkApp m F as) = LExpr.mkApp m (name F) (as.map name) := by
  induction as with
  | nil => simp [LExpr.mkApp]
  | cons a rest ih =>
    intro F h; simp only [LExpr.mkApp, List.map_cons]
    rw [ih _ (by intro _ _ _ h; cases h), name_app_of _ _ _ h]

/-- Naming maps the guard of a quantifier body through its parts. -/
private theorem name_guardObj (Γ : UnorderedProgram) (ty : Option LMonoTy) (k : QuantifierKind)
    (h o b : CExpr) :
    name (guardObj Γ ty k h o b) = guardObj Γ ty k (name h) (name o) (name b) :=
  guardObj_map name (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) Γ ty k h o b

/-- A term with no free variable is its own naming: naming acts only on reads. -/
private theorem name_of_closed : ∀ g : CExpr, g.freeVars = [] → name g = g
  | .const .., _ | .op .., _ | .bvar .., _ => rfl
  | .read .., h => by simp at h
  | .abs m n ty b, h => by
    simp only [LExpr.freeVars] at h; simp only [name, name_of_closed b h]
  | .quant m k n ty tr b, h => by
    simp only [LExpr.freeVars, List.append_eq_nil_iff] at h
    simp only [name, name_of_closed tr h.1, name_of_closed b h.2]
  | .app m f a, h => by
    simp only [LExpr.freeVars, List.append_eq_nil_iff] at h
    have hn : NotRead f := fun _ _ _ hf => by subst hf; simp at h
    rw [name_app_of _ _ _ hn, name_of_closed f h.1, name_of_closed a h.2]
  | .ite m c t e, h => by
    simp only [LExpr.freeVars, List.append_eq_nil_iff] at h
    simp only [name, name_of_closed c h.1.1, name_of_closed t h.1.2, name_of_closed e h.2]
  | .eq m a b, h => by
    simp only [LExpr.freeVars, List.append_eq_nil_iff] at h
    simp only [name, name_of_closed a h.1, name_of_closed b h.2]

/-- Naming maps the guard of a body by the range of its binder through its parts. -/
private theorem name_guardRangeAt (Γ : UnorderedProgram) (ty : Option LMonoTy) (k : QuantifierKind)
    (h b : CExpr) :
    name (guardRangeAt Γ ty k h b) = guardRangeAt Γ ty k (name h) (name b) :=
  guardRangeAt_map name (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) rfl
    (fun g hc _ _ => name_of_closed g (List.isEmpty_iff.mp hc))
    (fun g a hc _ _ => by
      have hn : NotRead g := fun _ _ _ hf => by subst hf; simp [LExpr.closed] at hc
      rw [name_app_of _ _ _ hn, name_of_closed g (List.isEmpty_iff.mp hc)]) Γ ty k h b

/-- Naming `x̂ t`. -/
private theorem name_atStamp_read (m : Core.ExpressionMetadata) (c : List Bool) (x : Core.CoreIdent)
    (ann : Option LMonoTy) (t : StateLabel) :
    name (atStamp c (some t) (.read m x ann)) = .read m (t.ident x) (ann.map unhatTy) := by
  simp [atStamp, stampAt, name, stampOf_stampLit]

mutual
/-- With every variable mutable, the elaboration that builds no redex is never the read of a
variable. -/
private theorem LocExpr.elabC_notRead (Γ c) : ∀ (e : LocExpr) (st : Option StateLabel),
    NotRead (LocExpr.elabC Γ (fun _ => true) false e c st)
  | .const _ _, _ | .bvar _ _, _ | .abs .., _ | .quant .., _ | .app .., _ | .ite .., _
  | .eq .., _ => nofun
  | .op _ o _, st => by
    simp only [LocExpr.elabC]; split
    · exact mkApp_notRead _ _ _ nofun
    · nofun
  | .read m l ty, st => Location.elabC_notRead Γ c m ty l st
/-- The elaboration of a read, as `LocExpr.elabC_notRead`. -/
private theorem Location.elabC_notRead (Γ c m ty) : ∀ (l : Location) (st : Option StateLabel),
    NotRead (Location.elabC Γ (fun _ => true) false m ty l c st)
  | .var _, _ => nofun
  | .field r f, st => by
    simp only [Location.elabC]; split
    · exact mkApp_notRead _ _ _ nofun
    · nofun
  | .elem a i, st => by
    simp only [Location.elabC]; split
    · exact mkApp_notRead _ _ _ nofun
    · nofun
  | .stateAt e t, _ => LocExpr.elabC_notRead Γ c e (some t)
end

mutual
/-- **Naming the elaboration that builds no redex is the erasure**: with every variable
mutable, under binders of the expression only, at the literal stamp `t`. -/
theorem LocExpr.name_elabC (Γ : UnorderedProgram) : ∀ (e : LocExpr) (d : Nat) (t : StateLabel),
    name (LocExpr.elabC Γ (fun _ => true) false e (List.replicate d true) (some t)) =
      LocExpr.lower Γ e t
  | .const _ _, _, _ => rfl
  | .op _ o _, d, t => by
    simp only [LocExpr.elabC, LocExpr.lower]
    cases Γ.findStateFunc? o.name
    · rfl
    · rw [name_mkApp _ _ _ (notRead_op _ _ _)]
      simp [StateFunc.callT, heapAt_rep, hatHeap, name_atStamp_read, Function.comp_def]
  | .bvar _ _, d, _ => by simp [LocExpr.elabC, LocExpr.lower, name, bIdx_rep_nil]
  | .read m l ty, d, t => Location.name_elabC Γ m ty l d t
  | .abs _ _ _ e, d, t => by
    have := LocExpr.name_elabC Γ e (d + 1) t
    simp only [List.replicate_succ] at this; simp [LocExpr.elabC, LocExpr.lower, name, this]
  | .quant _ k _ ty tr e, d, t => by
    have h1 := LocExpr.name_elabC Γ tr (d + 1) t
    have h2 := LocExpr.name_elabC Γ e (d + 1) t
    have h3 := heapAt_rep (d + 1)
    simp only [List.replicate_succ] at h1 h2 h3
    simp [LocExpr.elabC, LocExpr.lower, name, name_guardObj, name_guardRangeAt, h1, h2, h3,
      hatHeap, name_atStamp_read, guardRange_eq_guardRangeAt]
  | .app _ f e, d, t => by
    simp only [LocExpr.elabC, LocExpr.lower]
    rw [name_app_of _ _ _ (LocExpr.elabC_notRead Γ _ f _), LocExpr.name_elabC Γ f d t,
      LocExpr.name_elabC Γ e d t]
  | .ite _ a b e, d, t => by
    simp [LocExpr.elabC, LocExpr.lower, name, LocExpr.name_elabC Γ a d t,
      LocExpr.name_elabC Γ b d t, LocExpr.name_elabC Γ e d t]
  | .eq _ a b, d, t => by
    simp [LocExpr.elabC, LocExpr.lower, name, LocExpr.name_elabC Γ a d t,
      LocExpr.name_elabC Γ b d t]
/-- Naming the elaboration of a read, as `LocExpr.name_elabC`. -/
theorem Location.name_elabC (Γ m ty) : ∀ (l : Location) (d : Nat) (t : StateLabel),
    name (Location.elabC Γ (fun _ => true) false m ty l (List.replicate d true) (some t)) =
      Location.lower Γ m ty l t
  | .var x, _, t => by
    simp [Location.elabC, Location.lower, stampAt, name, stampOf_stampLit, Option.map_map,
      Function.comp_def, hatTy, unhatTy, LMonoTy.arrow]
  | .field r f, d, t => by
    simp only [Location.elabC, Location.lower]; cases Γ.findField? f <;> dsimp only
    · rw [name_app_of _ _ _ (notRead_app _ _ _),
        name_app_of _ unsupportedTerm _ (notRead_op _ _ _)]
      simp [unsupportedRead, heapAt_rep, hatHeap, name_atStamp_read, LocExpr.name_elabC Γ r d t]
      rfl
    · simp only [readT, apiCall]; rw [name_mkApp _ _ _ (notRead_op _ _ _)]
      simp [heapAt_rep, hatHeap, name_atStamp_read, LocExpr.name_elabC Γ r d t, fieldConst]
  | .elem a i, d, t => by
    simp only [Location.elabC, Location.lower]; cases ty <;> dsimp only
    · rw [name_app_of _ _ _ (notRead_app _ _ _),
        name_app_of _ unsupportedTerm _ (notRead_op _ _ _),
        name_app_of _ _ _ (LocExpr.elabC_notRead Γ _ a _)]
      simp [unsupportedRead, heapAt_rep, hatHeap, name_atStamp_read, LocExpr.name_elabC Γ a d t,
        LocExpr.name_elabC Γ i d t]; rfl
    · simp only [elemAtT, selectT, readT, apiCall]; rw [name_mkApp _ _ _ (notRead_op _ _ _),
        List.map_cons, name_mkApp _ _ _ (notRead_op _ _ _)]
      simp [heapAt_rep, hatHeap, name_atStamp_read, LocExpr.name_elabC Γ a d t,
        LocExpr.name_elabC Γ i d t, elemsField]
  | .stateAt e t', d, _ => by
    simp only [Location.elabC, Location.lower, Bool.false_eq_true, ite_false]
    exact LocExpr.name_elabC Γ e d t'
end

/-! ## The specification theorem -/

/-- **The named normal form of an annotation is its erasure**, every variable elaborated as
mutable, for an expression with no binder whose type erases to `$Stamp`. -/
theorem name_norm_elabAnnot (Γ : UnorderedProgram) (e : LocExpr)
    (h : LocExpr.noStampBinder Γ e) :
    name (norm (LocExpr.elabAnnot Γ (fun _ => true) e)) = LocExpr.lower Γ e := by
  rw [norm_elabAnnot _ _ e h]; exact LocExpr.name_elabC Γ e 0 .current

/-- **The named normal form of a computation is its erasure**: the named normal form of an
expression read at the current state is its erasure, for an expression with no binder whose type
erases to `$Stamp`. -/
theorem name_norm_elabPure (Γ : UnorderedProgram) (e : LocExpr)
    (h : LocExpr.noStampBinder Γ e) :
    name (norm (LocExpr.elabPure Γ e)) = LocExpr.lower Γ e := by
  rw [LocExpr.elabPure, LocExpr.norm_elabC _ _ e _ _ h]; exact LocExpr.name_elabC Γ e 0 .current

/-- **The named elaboration of a time-pure computation is its erasure**: a time-pure
expression needs no normalization; its named elaboration is its erasure. -/
theorem name_elabPure (Γ : UnorderedProgram) (e : LocExpr) (h : e.timePure) :
    name (LocExpr.elabPure Γ e) = LocExpr.lower Γ e := by
  rw [LocExpr.elabPure, LocExpr.elabC_timePure _ _ e _ _ h]; exact LocExpr.name_elabC Γ e 0 .current

/-- The erasure evaluates as the named normal form of the annotation. -/
theorem ceval_eq_elabAnnot (Γ : UnorderedProgram) (F : Fac) (σ : Store) (e : LocExpr)
    (h : LocExpr.noStampBinder Γ e) :
    ceval Γ F σ e =
      Core.Expression.eval F σ (name (norm (LocExpr.elabAnnot Γ (fun _ => true) e))) := by
  rw [name_norm_elabAnnot Γ e h]; rfl

/-- `ceval_stamp` for the meaning: the named normal
form of `e@t`, for a time-pure `e`, evaluates as that of `e` in the store read at `t`. -/
theorem ceval_stamp_elabAnnot (Γ : UnorderedProgram) (F : Fac)
    (σ : Store) (m : Core.ExpressionMetadata) (ty : Option LMonoTy) (e : LocExpr) (t : StateLabel)
    (he : e.timePure) (h : LocExpr.noStampBinder Γ e) :
    Core.Expression.eval F σ
        (name (norm (LocExpr.elabAnnot Γ (fun _ => true) (.read m (.stateAt e t) ty)))) =
      Core.Expression.eval F (σ ∘ t.ident)
        (name (norm (LocExpr.elabAnnot Γ (fun _ => true) e))) := by
  rw [← ceval_eq_elabAnnot Γ F σ (.read m (.stateAt e t) ty) h, ← ceval_eq_elabAnnot Γ F _ e h]
  exact ceval_stamp Γ F σ m ty e t he

/-- The push laws of the erasure (`push_app`, …) are laws of the meaning: two expressions with
the same erasure have the same named normal form. -/
theorem name_norm_elabAnnot_eq (Γ : UnorderedProgram) (e e' : LocExpr)
    (h : LocExpr.noStampBinder Γ e) (h' : LocExpr.noStampBinder Γ e')
    (hl : LocExpr.lower Γ e = LocExpr.lower Γ e') :
    name (norm (LocExpr.elabAnnot Γ (fun _ => true) e)) =
      name (norm (LocExpr.elabAnnot Γ (fun _ => true) e')) := by
  rw [name_norm_elabAnnot Γ e h, name_norm_elabAnnot Γ e' h', hl]

/-- **Immutable variables as values**: elaborating
an immutable `x` as a value gives `x@t` the denotation it has with `x` mutable, when `x` has the
same value at the stamp `t` as now. -/
theorem ceval_immutable_elabAnnot (Γ : UnorderedProgram) (F : Fac)
    (σ : Store) (isMut : Core.CoreIdent → Bool) (m mx : Core.ExpressionMetadata)
    (ty tx : Option LMonoTy) (x : Core.CoreIdent) (t : StateLabel) (hx : isMut x = false)
    (hσ : σ (t.ident x) = σ x) :
    Core.Expression.eval F σ
        (name (norm (LocExpr.elabAnnot Γ isMut (.read m (.stateAt (.read mx (.var x) tx) t) ty)))) =
      Core.Expression.eval F σ (name (norm (LocExpr.elabAnnot Γ (fun _ => true)
        (.read m (.stateAt (.read mx (.var x) tx) t) ty)))) := by
  rw [← ceval_eq_elabAnnot Γ F σ _ rfl, ceval_var_stamp Γ F σ m mx ty tx x t hσ,
    norm_elabAnnot _ _ _ rfl]
  simp [LocExpr.elabC, Location.elabC, hx, name, ceval, eraseExpr, LocExpr.lower, Location.lower]


/-! ## Naming preserves denotation -/

/-- The sort of the stamps. -/
abbrev stampSort : LSort := .tcons "$Stamp" []

section
variable (tc : TyConstrInterp) (op : OpInterp tc)

/-- The stamp `t` under the operator interpretation `op`: the value of its literal. -/
@[expose] noncomputable def stampVal (vt : TyVarVal) : StateLabel → TyDenote tc vt stampTy
  | .entry => op "$stamp.entry" stampSort
  | .current => op "$stamp.current" stampSort
  | .custom l => (op "$stamp.label" (.tcons "arrow" [.tcons "cpString" [], stampSort]) :
      SortDenote tc (.tcons "cpString" []) → SortDenote tc stampSort)
      (Strata.Str.StrOf.ofLeanString l)

/-- `f s`: a value of `$Stamp → A` at a stamp. -/
@[expose] def hatApp {vt : TyVarVal} {A : LMonoTy} (f : TyDenote tc vt (hatTy A))
    (s : SortDenote tc stampSort) : TyDenote tc vt A := f s

/-- A stamp literal has type `$Stamp` and denotes its stamp. -/
private theorem stampOf_spec (fv : FreeVarVal Core.CoreLParams tc) (vt : TyVarVal) :
    ∀ (s : CExpr) (t : StateLabel), stampOf? s = some t → ∀ {Δ : List LMonoTy},
      ∃ h : s.HasTypeA Δ stampTy, ∀ bv : BVarVal tc vt Δ,
        LExpr.denote tc op fv vt bv s stampTy h = stampVal tc op vt t
  | .op m o (some ty), t, hs, Δ => by
    simp only [stampOf?] at hs
    split at hs
    · simp at hs
    · rename_i hty; simp only [ne_eq, Decidable.not_not] at hty; subst hty
      refine ⟨.op, fun bv => ?_⟩
      rw [denote_op]
      split at hs
      · cases hs; rename_i ho; simp only [stampVal, ho]; rfl
      · split at hs
        · cases hs; rename_i _ ho; simp only [stampVal, ho]; rfl
        · simp at hs
  | .app m (.op m1 o (some ty)) (.const m2 (.strConst .codePoints s)), t, hs, Δ => by
    simp only [stampOf?] at hs
    split at hs
    · rename_i hc; obtain ⟨ho, rfl⟩ := hc
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 hs
      obtain rfl : Strata.Str.StrOf.ofLeanString l = s := Strata.Str.StrOf.ext
        ((Strata.Str.StrOf.val_ofLeanString l).trans (Strata.Str.ofLeanString_of_toLeanString? hl))
      have hk : (LExpr.const m2 (.strConst .codePoints (Strata.Str.StrOf.ofLeanString l)) :
        CExpr).HasTypeA Δ labelTy := .const rfl
      refine ⟨.app .op hk, fun bv => ?_⟩
      rw [denote_app _ .op hk, denote_op, denote_const]
      simp only [stampVal, ho]
      rfl
    · simp at hs
end

/-- An annotation of a stamp-dependent variable: none, or a type `$Stamp → A`. -/
@[expose] def hatAnnOk : Option LMonoTy → Bool
  | none => true
  | some B => decide (B = hatTy (unhatTy B))

/-- Whether every free variable of a term is read at a stamp literal, `x̂ t`, with an annotation
`$Stamp → A` or none. -/
@[expose] def stampedReads : CExpr → Bool
  | .app _ (.read _ _ ann) s => (stampOf? s).isSome && hatAnnOk ann
  | .app _ f a => stampedReads f && stampedReads a
  | .read .. => false
  | .abs _ _ _ b => stampedReads b
  | .quant _ _ _ _ tr b => stampedReads tr && stampedReads b
  | .ite _ c t e => stampedReads c && stampedReads t && stampedReads e
  | .eq _ a b => stampedReads a && stampedReads b
  | _ => true

/-- Naming an abstraction names its body. -/
private theorem name_abs (m : Core.ExpressionMetadata) (n ty) (b : CExpr) :
    name (.abs m n ty b) = .abs m n ty (name b) := rfl
/-- Naming a quantifier names its trigger and body. -/
private theorem name_quant (m : Core.ExpressionMetadata) (k n ty) (tr b : CExpr) :
    name (.quant m k n ty tr b) = .quant m k n ty (name tr) (name b) := rfl
/-- Naming a conditional names its parts. -/
private theorem name_ite (m : Core.ExpressionMetadata) (c t e : CExpr) :
    name (.ite m c t e) = .ite m (name c) (name t) (name e) := rfl
/-- Naming an equation names its sides. -/
private theorem name_eq (m : Core.ExpressionMetadata) (a b : CExpr) :
    name (.eq m a b) = .eq m (name a) (name b) := rfl

/-- Naming keeps a bound variable. -/
private theorem name_bvar (m : Core.ExpressionMetadata) (i : Nat) :
    name (.bvar m i) = .bvar m i := rfl
/-- Naming keeps a constant. -/
private theorem name_const (m : Core.ExpressionMetadata) (k : LConst) :
    name (.const m k) = .const m k := rfl

/-- An admissible annotation is a type `$Stamp → C`. -/
private theorem hatAnnOk_some {B : LMonoTy} (h : hatAnnOk (some B) = true) : ∃ C, B = hatTy C := by
  exact ⟨unhatTy B, of_decide_eq_true h⟩


/-- `stampedReads` of an application of a non-read. -/
private theorem stampedReads_app_of (m : Core.ExpressionMetadata) (F a : CExpr) (h : NotRead F) :
    stampedReads (.app m F a) = (stampedReads F && stampedReads a) := by
  cases F <;> first | rfl | exact absurd rfl (h _ _ _)

/-- A term with no free variable has every read stamped: it has none. -/
private theorem stampedReads_of_closed : ∀ g : CExpr, g.freeVars = [] → stampedReads g = true
  | .const .., _ | .op .., _ | .bvar .., _ => rfl
  | .read .., h => by simp at h
  | .abs m n ty b, h => by
    simp only [LExpr.freeVars] at h; simp only [stampedReads, stampedReads_of_closed b h]
  | .quant m k n ty tr b, h => by
    simp only [LExpr.freeVars, List.append_eq_nil_iff] at h
    simp only [stampedReads, stampedReads_of_closed tr h.1, stampedReads_of_closed b h.2,
      Bool.and_self]
  | .app m f a, h => by
    simp only [LExpr.freeVars, List.append_eq_nil_iff] at h
    have hn : NotRead f := fun _ _ _ hf => by subst hf; simp at h
    rw [stampedReads_app_of _ _ _ hn, stampedReads_of_closed f h.1, stampedReads_of_closed a h.2]
    rfl
  | .ite m c t e, h => by
    simp only [LExpr.freeVars, List.append_eq_nil_iff] at h
    simp only [stampedReads, stampedReads_of_closed c h.1.1, stampedReads_of_closed t h.1.2,
      stampedReads_of_closed e h.2, Bool.and_self]
  | .eq m a b, h => by
    simp only [LExpr.freeVars, List.append_eq_nil_iff] at h
    simp only [stampedReads, stampedReads_of_closed a h.1, stampedReads_of_closed b h.2,
      Bool.and_self]

/-- `stampedReads` of an iterated application of a non-read. -/
private theorem stampedReads_mkApp (m : Core.ExpressionMetadata) (as : List CExpr) :
    ∀ F : CExpr, NotRead F →
      stampedReads (LExpr.mkApp m F as) = (stampedReads F && as.all stampedReads) := by
  induction as with
  | nil => simp [LExpr.mkApp]
  | cons a rest ih =>
    intro F h; simp only [LExpr.mkApp, List.all_cons]
    rw [ih _ (by intro _ _ _ h; cases h), stampedReads_app_of _ _ _ h, Bool.and_assoc]

/-- A variable read at a stamp literal has its reads stamped when its annotation is admissible. -/
private theorem stampedReads_atStamp_read (m : Core.ExpressionMetadata) (c : List Bool)
    (x : Core.CoreIdent) (ann : Option LMonoTy) (t : StateLabel) :
    stampedReads (atStamp c (some t) (.read m x ann)) = hatAnnOk ann := by
  simp [atStamp, stampAt, stampedReads, stampOf_stampLit]

mutual
/-- The elaboration with every variable mutable, read at a stamp, reads every variable at a stamp
literal. -/
theorem LocExpr.stampedReads_elabC (Γ : UnorderedProgram) :
    ∀ (e : LocExpr) (d : Nat) (t : StateLabel),
    stampedReads (LocExpr.elabC Γ (fun _ => true) false e (List.replicate d true) (some t))
  | .const _ _, _, _ => rfl
  | .op _ o _, d, t => by
    simp only [LocExpr.elabC]
    cases Γ.findStateFunc? o.name
    · rfl
    · rw [stampedReads_mkApp _ _ _ (notRead_op _ _ _)]
      simp [heapAt_rep, hatHeap, stampedReads_atStamp_read, hatAnnOk, stampedReads]
  | .bvar _ _, _, _ => rfl
  | .read m l ty, d, t => Location.stampedReads_elabC Γ m ty l d t
  | .abs _ _ _ e, d, t => by
    have := LocExpr.stampedReads_elabC Γ e (d + 1) t
    simp only [List.replicate_succ] at this; simpa [LocExpr.elabC, stampedReads] using this
  | .quant _ _ _ _ tr e, d, t => by
    have h1 := LocExpr.stampedReads_elabC Γ tr (d + 1) t
    have h2 := LocExpr.stampedReads_elabC Γ e (d + 1) t
    have h3 := heapAt_rep (d + 1)
    simp only [List.replicate_succ] at h1 h2 h3
    simp only [LocExpr.elabC, stampedReads, h1, Bool.true_and]
    have hH : stampedReads (atStamp (true :: List.replicate d true) (some t)
        (heapAt (true :: List.replicate d true))) = true := by
      simp [h3, hatHeap, stampedReads_atStamp_read, hatAnnOk]
    exact guardObj_all stampedReads (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) Γ _ _ hH rfl
      (guardRangeAt_all stampedReads (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) rfl
        (fun g hc _ _ => stampedReads_of_closed g (List.isEmpty_iff.mp hc))
        (fun g a hc _ _ => by
          have hn : NotRead g := fun _ _ _ hf => by subst hf; simp [LExpr.closed] at hc
          rw [stampedReads_app_of _ _ _ hn, stampedReads_of_closed g (List.isEmpty_iff.mp hc),
            Bool.true_and]) Γ _ _ hH h2)
  | .app _ f e, d, t => by
    simp only [LocExpr.elabC]
    rw [stampedReads_app_of _ _ _ (LocExpr.elabC_notRead Γ _ f _),
      LocExpr.stampedReads_elabC Γ f d t, LocExpr.stampedReads_elabC Γ e d t]; rfl
  | .ite _ a b e, d, t => by
    simp [LocExpr.elabC, stampedReads, LocExpr.stampedReads_elabC Γ a d t,
      LocExpr.stampedReads_elabC Γ b d t, LocExpr.stampedReads_elabC Γ e d t]
  | .eq _ a b, d, t => by
    simp [LocExpr.elabC, stampedReads, LocExpr.stampedReads_elabC Γ a d t,
      LocExpr.stampedReads_elabC Γ b d t]
/-- The elaboration of a location with every variable mutable reads every variable at a stamp
literal. -/
theorem Location.stampedReads_elabC (Γ m ty) : ∀ (l : Location) (d : Nat) (t : StateLabel),
    stampedReads (Location.elabC Γ (fun _ => true) false m ty l (List.replicate d true) (some t))
  | .var x, _, t => by
    cases ty <;> simp [Location.elabC, stampAt, stampedReads, stampOf_stampLit, hatAnnOk, hatTy,
      unhatTy, LMonoTy.arrow]
  | .field r f, d, t => by
    simp only [Location.elabC]; cases Γ.findField? f <;> dsimp only
    · rw [stampedReads_app_of _ _ _ (notRead_app _ _ _),
        stampedReads_app_of _ unsupportedTerm _ (notRead_op _ _ _)]
      simp [heapAt_rep, hatHeap, stampedReads_atStamp_read, LocExpr.stampedReads_elabC Γ r d t,
        hatAnnOk, unsupportedTerm, stampedReads]
    · simp only [readT, apiCall]; rw [stampedReads_mkApp _ _ _ (notRead_op _ _ _)]
      simp [heapAt_rep, hatHeap, stampedReads_atStamp_read, LocExpr.stampedReads_elabC Γ r d t,
        fieldConst, hatAnnOk, stampedReads]
  | .elem a i, d, t => by
    simp only [Location.elabC]; cases ty <;> dsimp only
    · rw [stampedReads_app_of _ _ _ (notRead_app _ _ _),
        stampedReads_app_of _ unsupportedTerm _ (notRead_op _ _ _),
        stampedReads_app_of _ _ _ (LocExpr.elabC_notRead Γ _ a _)]
      simp [heapAt_rep, hatHeap, stampedReads_atStamp_read, LocExpr.stampedReads_elabC Γ a d t,
        LocExpr.stampedReads_elabC Γ i d t, hatAnnOk, unsupportedTerm, stampedReads]
    · simp only [elemAtT, selectT, readT, apiCall]; rw [stampedReads_mkApp _ _ _ (notRead_op _ _ _),
        List.all_cons, stampedReads_mkApp _ _ _ (notRead_op _ _ _)]
      simp [heapAt_rep, hatHeap, stampedReads_atStamp_read, LocExpr.stampedReads_elabC Γ a d t,
        LocExpr.stampedReads_elabC Γ i d t, elemsField, hatAnnOk, stampedReads]
  | .stateAt e t', d, _ => by
    simp only [Location.elabC, Bool.false_eq_true, ite_false]
    exact LocExpr.stampedReads_elabC Γ e d t'
end

/-- The annotation `$Stamp → A` for a variable that `ann` annotates `A`. -/
@[expose] def hatAnn (ann : Core.CoreIdent → Option LMonoTy) : Core.CoreIdent → Option LMonoTy :=
  fun x => (ann x).map hatTy

/-- Annotation keeps a stamp literal. -/
private theorem annotateFvars_of_stampOf (ann : Core.CoreIdent → Option LMonoTy) :
    ∀ (s : CExpr) (t : StateLabel), stampOf? s = some t → s.annotateFvars ann = s
  | .op .., _, _ => by simp
  | .app _ (.op ..) (.const ..), _, _ => by simp
  | .app _ (.op _ _ _) (.op ..), _, h | .app _ (.op _ _ _) (.bvar ..), _, h
  | .app _ (.op _ _ _) (.read ..), _, h | .app _ (.op _ _ _) (.abs ..), _, h
  | .app _ (.op _ _ _) (.quant ..), _, h | .app _ (.op _ _ _) (.app ..), _, h
  | .app _ (.op _ _ _) (.ite ..), _, h | .app _ (.op _ _ _) (.eq ..), _, h => by
    simp [stampOf?] at h
  | .app _ (.const ..) _, _, h | .app _ (.bvar ..) _, _, h | .app _ (.read ..) _, _, h
  | .app _ (.abs ..) _, _, h | .app _ (.quant ..) _, _, h | .app _ (.app ..) _, _, h
  | .app _ (.ite ..) _, _, h | .app _ (.eq ..) _, _, h => by simp [stampOf?] at h
  | .const .., _, h | .bvar .., _, h | .read .., _, h | .abs .., _, h | .quant .., _, h
  | .ite .., _, h | .eq .., _, h => by simp [stampOf?] at h

/-- Annotation keeps a non-read a non-read. -/
private theorem annotateFvars_notRead (ann : Core.CoreIdent → Option LMonoTy) (F : CExpr)
    (h : NotRead F) :
    NotRead (F.annotateFvars ann) := by
  cases F <;> first | exact absurd rfl (h _ _ _) | (intro _ _ _ h; simp at h)

/-- The reads of an elaborated term, as `Sem.name` names them: `x̂ t`, the free variable `x`
applied to the literal of the stamp `t`, is a read of `x` at `t`, and any other free variable a
read at `current`. -/
@[expose] def _root_.Cortex.TypeCheck.stampReads : CExpr → List (StateLabel × Core.CoreIdent)
  | .read _ x _ => [(.current, x)]
  | .app _ (.read _ x _) s => match stampOf? s with
    | some t => [(t, x)]
    | none => (.current, x) :: TypeCheck.stampReads s
  | .app _ f a => TypeCheck.stampReads f ++ TypeCheck.stampReads a
  | .abs _ _ _ b => TypeCheck.stampReads b
  | .quant _ _ _ _ tr b => TypeCheck.stampReads tr ++ TypeCheck.stampReads b
  | .ite _ c t e => TypeCheck.stampReads c ++ TypeCheck.stampReads t ++ TypeCheck.stampReads e
  | .eq _ a b => TypeCheck.stampReads a ++ TypeCheck.stampReads b
  | _ => []

/-- The reads of the named normal form of the check `e` of `prog`, each with its stamp
(`stampReads`): the names of its erasure, since the named normal form is the erasure
(`Sem.name_norm_elabAnnot`). -/
@[expose] def _root_.Cortex.TypeCheck.annotReads (prog : UnorderedProgram) (e : LocExpr) :
    List (StateLabel × Core.CoreIdent) :=
  TypeCheck.stampReads (norm (LocExpr.elabAnnot prog (fun _ => true) e))

/-- The reads of an application of a term that is not the read of a variable are those of its
two parts. -/
private theorem stampReads_app_notRead {m : Core.ExpressionMetadata} {f a : CExpr} (h : NotRead f) :
    TypeCheck.stampReads (.app m f a) = TypeCheck.stampReads f ++ TypeCheck.stampReads a := by
  cases f <;> first | rfl | exact absurd rfl (h _ _ _)

/-- Annotating the variables of a term whose reads are stamped keeps its reads. -/
private theorem stampReads_annotate (ann : Core.CoreIdent → Option LMonoTy) :
    ∀ E : CExpr, stampedReads E → TypeCheck.stampReads (E.annotateFvars ann) =
      TypeCheck.stampReads E
  | .app m f a, hr => by
    by_cases hf : ∃ m' x an, f = .read m' x an
    · obtain ⟨m', x, an, rfl⟩ := hf
      simp only [stampedReads, Bool.and_eq_true, Option.isSome_iff_exists] at hr
      obtain ⟨⟨t, ht⟩, -⟩ := hr
      simp [LExpr.annotateFvars_app, LExpr.annotateFvars_read,
        annotateFvars_of_stampOf ann a t ht, TypeCheck.stampReads, ht]
    · have hnr : NotRead f := fun m' x an heq => hf ⟨m', x, an, heq⟩
      rw [stampedReads_app_of _ _ _ hnr, Bool.and_eq_true] at hr
      rw [LExpr.annotateFvars_app, stampReads_app_notRead (annotateFvars_notRead ann f hnr),
        stampReads_app_notRead hnr, stampReads_annotate ann f hr.1,
        stampReads_annotate ann a hr.2]
  | .abs m n ty b, hr => by
    rw [LExpr.annotateFvars_abs]; exact stampReads_annotate ann b hr
  | .quant m k n ty tr b, hr => by
    simp only [stampedReads, Bool.and_eq_true] at hr
    simp [LExpr.annotateFvars_quant, TypeCheck.stampReads, stampReads_annotate ann tr hr.1,
      stampReads_annotate ann b hr.2]
  | .ite m c t e, hr => by
    simp only [stampedReads, Bool.and_eq_true] at hr
    simp [LExpr.annotateFvars_ite, TypeCheck.stampReads, stampReads_annotate ann c hr.1.1,
      stampReads_annotate ann t hr.1.2, stampReads_annotate ann e hr.2]
  | .eq m a b, hr => by
    simp only [stampedReads, Bool.and_eq_true] at hr
    simp [LExpr.annotateFvars_eq, TypeCheck.stampReads, stampReads_annotate ann a hr.1,
      stampReads_annotate ann b hr.2]
  | .const .., _ | .op .., _ | .bvar .., _ => by simp
  | .read .., hr => absurd hr (by simp [stampedReads])

/-- Naming commutes with annotation, `ann` at `t.ident x` and `$Stamp → ann` at `x`, when the
name of each read `(t, x)` of the term (`TypeCheck.stampReads`) has the annotation of its
variable; annotation keeps the reads stamped. -/
private theorem name_annotateFvars (ann : Core.CoreIdent → Option LMonoTy) :
    ∀ E : CExpr, stampedReads E →
      (∀ t x, (t, x) ∈ TypeCheck.stampReads E → ann (t.ident x) = ann x) →
      name (E.annotateFvars (hatAnn ann)) = (name E).annotateFvars ann ∧
        stampedReads (E.annotateFvars (hatAnn ann))
  | .app m f a, hr, hs => by
    by_cases hf : ∃ m' x an, f = .read m' x an
    · obtain ⟨m', x, an, rfl⟩ := hf
      simp only [stampedReads, Bool.and_eq_true, Option.isSome_iff_exists] at hr
      obtain ⟨⟨t, ht⟩, hann⟩ := hr
      have ha := annotateFvars_of_stampOf (hatAnn ann) a t ht
      have hx : ann (t.ident x) = ann x := hs t x (by simp [TypeCheck.stampReads, ht])
      simp only [LExpr.annotateFvars_app, LExpr.annotateFvars_read, ha, name, ht,
        LocShape.mapChildren_identifier, LocShape.toVar?_identifier, hx, stampedReads]
      cases hx : ann x
      · simpa [hatAnn, hx] using hann
      · simp [hatAnn, hx, hatAnnOk, unhatTy, hatTy, LMonoTy.arrow]
    · have hnr : NotRead f := fun m' x an heq => hf ⟨m', x, an, heq⟩
      rw [stampedReads_app_of _ _ _ hnr, Bool.and_eq_true] at hr
      rw [stampReads_app_notRead hnr] at hs
      have ihf := name_annotateFvars ann f hr.1 fun _ _ h => hs _ _ (List.mem_append_left _ h)
      have iha := name_annotateFvars ann a hr.2
        fun _ _ h => hs _ _ (List.mem_append_right _ h)
      have hnr' := annotateFvars_notRead (hatAnn ann) f hnr
      rw [LExpr.annotateFvars_app, name_app_of _ _ _ hnr', name_app_of _ _ _ hnr,
        stampedReads_app_of _ _ _ hnr', LExpr.annotateFvars_app, ihf.1, iha.1, ihf.2, iha.2]
      simp
  | .abs m n ty b, hr, hs => by
    have ih := name_annotateFvars ann b hr hs
    simp only [LExpr.annotateFvars_abs, name_abs, stampedReads]; exact ⟨by rw [ih.1], ih.2⟩
  | .quant m k n ty tr b, hr, hs => by
    simp only [stampedReads, Bool.and_eq_true] at hr
    simp only [TypeCheck.stampReads, List.mem_append] at hs
    have i1 := name_annotateFvars ann tr hr.1 fun t x h => hs t x (.inl h)
    have i2 := name_annotateFvars ann b hr.2 fun t x h => hs t x (.inr h)
    simp [LExpr.annotateFvars_quant, name_quant, stampedReads, i1.1, i1.2, i2.1, i2.2]
  | .ite m c t e, hr, hs => by
    simp only [stampedReads, Bool.and_eq_true] at hr
    simp only [TypeCheck.stampReads, List.mem_append] at hs
    have i1 := name_annotateFvars ann c hr.1.1 fun t x h => hs t x (.inl (.inl h))
    have i2 := name_annotateFvars ann t hr.1.2 fun t x h => hs t x (.inl (.inr h))
    have i3 := name_annotateFvars ann e hr.2 fun t x h => hs t x (.inr h)
    simp [LExpr.annotateFvars_ite, name_ite, stampedReads, i1.1, i1.2, i2.1, i2.2, i3.1, i3.2]
  | .eq m a b, hr, hs => by
    simp only [stampedReads, Bool.and_eq_true] at hr
    simp only [TypeCheck.stampReads, List.mem_append] at hs
    have i1 := name_annotateFvars ann a hr.1 fun t x h => hs t x (.inl h)
    have i2 := name_annotateFvars ann b hr.2 fun t x h => hs t x (.inr h)
    simp [LExpr.annotateFvars_eq, name_eq, stampedReads, i1.1, i1.2, i2.1, i2.2]
  | .const .., _, _ | .op .., _, _ | .bvar .., _, _ => by
    simp [name_const, name_bvar, stampedReads]
  | .read .., hr, _ => absurd hr (by simp [stampedReads])

section
variable (tc : TyConstrInterp) (op : OpInterp tc) (vt : TyVarVal)
  (fv fv' : FreeVarVal Core.CoreLParams tc)

/-- **Naming preserves denotation, read by read.** A term whose free variables are all read at
stamp literals, `x̂ t`, denotes under `fv` what its naming denotes under `fv'`, when `fv'` gives
`t.ident x` the value of `x̂` (under `fv`) at the stamp `t` for each read `(t, x)` of the term
(`TypeCheck.stampReads`). -/
theorem denote_name : ∀ (E : CExpr)
    (_ : ∀ (x : Core.CoreIdent) (t : StateLabel) (A : LMonoTy), (t, x) ∈ TypeCheck.stampReads E →
      fv' (t.ident x) (A.substTyVars vt) =
        hatApp tc (vt := vt) (A := A) (fv x ((hatTy A).substTyVars vt)) (stampVal tc op vt t))
    {Δ : List LMonoTy} {τ : LMonoTy} (h' : (name E).HasTypeA Δ τ), stampedReads E →
      ∃ h : E.HasTypeA Δ τ, ∀ bv : BVarVal tc vt Δ, LExpr.denote tc op fv' vt bv (name E) τ h' =
        LExpr.denote tc op fv vt bv E τ h
  | .app m f a, H, Δ, τ, h', hr => by
    by_cases hf : ∃ m' x ann, f = .read m' x ann
    · obtain ⟨m', x, ann, rfl⟩ := hf
      simp only [stampedReads, Bool.and_eq_true, Option.isSome_iff_exists] at hr
      obtain ⟨⟨t, ht⟩, hann⟩ := hr
      obtain ⟨hs, hsv⟩ := stampOf_spec tc op fv vt a t ht (Δ := Δ)
      simp only [name, ht] at h' ⊢
      cases ann with
      | none => exact absurd (LExpr.HasTypeA_to_typeCheck h') (by simp)
      | some B =>
        obtain ⟨C, rfl⟩ := hatAnnOk_some hann
        have h'' : (LExpr.read m' (t.ident x) (some C) : CExpr).HasTypeA Δ τ := h'
        have hτ : τ = C := HasTypeA.fvar_inv h''
        subst hτ
        show ∃ h, ∀ bv : BVarVal tc vt Δ,
          LExpr.denote tc op fv' vt bv (.read m' (t.ident x) (some τ)) τ h'' = _
        have hr' : (LExpr.read m' x (some (hatTy τ)) : CExpr).HasTypeA Δ (.arrow stampTy τ) :=
          .read (fun c hc => by simp at hc)
        refine ⟨.app hr' hs, fun bv => ?_⟩
        rw [denote_app _ hr' hs, denote_fvar, denote_fvar, hsv bv]
        exact H x t τ (by simp [TypeCheck.stampReads, ht])
    · have hnr : NotRead f := fun m' x ann heq => hf ⟨m', x, ann, heq⟩
      rw [stampedReads_app_of _ _ _ hnr, Bool.and_eq_true] at hr
      rw [stampReads_app_notRead hnr] at H
      have hn := name_app_of m f a hnr
      have h2 : (LExpr.app m (name f) (name a) : CExpr).HasTypeA Δ τ := hn ▸ h'
      obtain ⟨aty, hf', ha'⟩ := HasTypeA.app_inv h2
      obtain ⟨hf0, ef⟩ := denote_name f
        (fun x t A h => H x t A (List.mem_append_left _ h)) hf' hr.1
      obtain ⟨ha0, ea⟩ := denote_name a
        (fun x t A h => H x t A (List.mem_append_right _ h)) ha' hr.2
      refine ⟨.app hf0 ha0, fun bv => ?_⟩
      rw [denote_eqE tc op fv' vt bv hn h' h2, denote_app _ hf' ha', denote_app _ hf0 ha0, ef bv,
        ea bv]
  | .abs m n ty b, H, Δ, τ, h', hr => by
    cases ty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h') (by simp [name])
    | some aty =>
      have h2 : (LExpr.abs m n (some aty) (name b) : CExpr).HasTypeA Δ τ := h'
      obtain ⟨rty, rfl, hb'⟩ := HasTypeA.abs_inv h2
      obtain ⟨hb0, eb⟩ := denote_name b H hb' hr
      refine ⟨.abs hb0, fun bv => ?_⟩
      rw [denote_eqE tc op fv' vt bv (name_abs m n _ b) h' h2,
        denote_abs _ hb' h2, denote_abs _ hb0]
      funext x; exact eb (.cons x bv)
  | .quant m k n ty tr b, H, Δ, τ, h', hr => by
    cases ty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h') (by simp [name])
    | some qty =>
      have h2 : (LExpr.quant m k n (some qty) (name tr) (name b) : CExpr).HasTypeA Δ τ := h'
      obtain ⟨_, rfl, htr', hb'⟩ := HasTypeA.quant_inv h2
      simp only [stampedReads, Bool.and_eq_true] at hr
      simp only [TypeCheck.stampReads, List.mem_append] at H
      obtain ⟨htr0, -⟩ := denote_name tr (fun x t A h => H x t A (.inl h)) htr' hr.1
      obtain ⟨hb0, eb⟩ := denote_name b (fun x t A h => H x t A (.inr h)) hb' hr.2
      refine ⟨.quant htr0 hb0, fun bv => ?_⟩
      rw [denote_eqE tc op fv' vt bv (name_quant m k n _ tr b) h' h2]
      exact denote_quant_congr hb' hb0 h2 _ fun x => eb (.cons x bv)
  | .ite m c t e, H, Δ, τ, h', hr => by
    have h2 : (LExpr.ite m (name c) (name t) (name e) : CExpr).HasTypeA Δ τ := h'
    obtain ⟨hc', ht', he'⟩ := HasTypeA.ite_inv h2
    simp only [stampedReads, Bool.and_eq_true] at hr
    simp only [TypeCheck.stampReads, List.mem_append] at H
    obtain ⟨hc0, ec⟩ := denote_name c (fun x t A h => H x t A (.inl (.inl h))) hc' hr.1.1
    obtain ⟨ht0, et⟩ := denote_name t (fun x t A h => H x t A (.inl (.inr h))) ht' hr.1.2
    obtain ⟨he0, ee⟩ := denote_name e (fun x t A h => H x t A (.inr h)) he' hr.2
    refine ⟨.ite hc0 ht0 he0, fun bv => ?_⟩
    rw [denote_eqE tc op fv' vt bv (name_ite m c t e) h' h2,
      denote_ite _ hc' ht' he', denote_ite _ hc0 ht0 he0, ec bv, et bv, ee bv]
  | .eq m a b, H, Δ, τ, h', hr => by
    have h2 : (LExpr.eq m (name a) (name b) : CExpr).HasTypeA Δ τ := h'
    obtain ⟨ty, rfl, ha', hb'⟩ := HasTypeA.eq_inv h2
    simp only [stampedReads, Bool.and_eq_true] at hr
    simp only [TypeCheck.stampReads, List.mem_append] at H
    obtain ⟨ha0, ea⟩ := denote_name a (fun x t A h => H x t A (.inl h)) ha' hr.1
    obtain ⟨hb0, eb⟩ := denote_name b (fun x t A h => H x t A (.inr h)) hb' hr.2
    refine ⟨.eq ha0 hb0, fun bv => ?_⟩
    rw [denote_eqE tc op fv' vt bv (name_eq m a b) h' h2]
    by_cases heq : LExpr.denote tc op fv vt bv a ty ha0 = LExpr.denote tc op fv vt bv b ty hb0
    · rw [denote_eq_true _ ha' hb' _ (by rw [ea bv, eb bv]; exact heq),
        denote_eq_true _ ha0 hb0 _ heq]
    · rw [denote_eq_false _ ha' hb' _ (by rw [ea bv, eb bv]; exact heq),
        denote_eq_false _ ha0 hb0 _ heq]
  | .const m k, _, Δ, τ, h', _ =>
    have h2 : (LExpr.const m k : CExpr).HasTypeA Δ τ := h'
    ⟨h2, fun bv => by
      rw [denote_eqE tc op fv' vt bv (name_const m k) h' h2, denote_const, denote_const]⟩
  | .op m o ty, _, Δ, τ, h', _ => by
    cases ty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h') (by simp [name])
    | some ty =>
      have h2 : (LExpr.op m o (some ty) : CExpr).HasTypeA Δ τ := h'
      exact ⟨h2, fun bv => by
        rw [denote_eqE tc op fv' vt bv (name_op m o _) h' h2, denote_op, denote_op]⟩
  | .bvar m i, _, Δ, τ, h', _ =>
    have h2 : (LExpr.bvar m i : CExpr).HasTypeA Δ τ := h'
    ⟨h2, fun bv => by
      rw [denote_eqE tc op fv' vt bv (name_bvar m i) h' h2, denote_bvar, denote_bvar]⟩
  | .read .., _, _, _, _, hr => absurd hr (by simp [stampedReads])
end

section
variable (tc : TyConstrInterp) (op : OpInterp tc) (vt : TyVarVal)

/-- The stamp environment of a valuation `fv'`: `x̂` at a sort `S → B` maps the stamp `t` to the
value of `t.ident x` at `B`, and other values to that of `x`. -/
@[expose] noncomputable def hatVal (fv' : FreeVarVal Core.CoreLParams tc) :
    FreeVarVal Core.CoreLParams tc :=
  fun x s => match s with
    | .tcons "arrow" [_, b] => fun st => open Classical in
        if h : ∃ t, HEq st (stampVal tc op vt t) then fv' (h.choose.ident x) b else fv' x b
    | s => fv' x s

/-- The stamp environment of `fv'` meets the premise of `denote_name`, when distinct stamps denote
distinct values. -/
theorem hatVal_spec (fv' : FreeVarVal Core.CoreLParams tc)
    (hinj : ∀ t t', stampVal tc op vt t = stampVal tc op vt t' → t = t')
    (x : Core.CoreIdent) (t : StateLabel) (A : LMonoTy) :
    fv' (t.ident x) (A.substTyVars vt) =
      hatApp tc (vt := vt) (A := A) (hatVal tc op vt fv' x ((hatTy A).substTyVars vt))
        (stampVal tc op vt t) := by
  have h : ∃ t', HEq (stampVal tc op vt t) (stampVal tc op vt t') := ⟨t, .rfl⟩
  show _ = (open Classical in if h : ∃ t', HEq (stampVal tc op vt t) (stampVal tc op vt t')
    then fv' (h.choose.ident x) (A.substTyVars vt) else fv' x (A.substTyVars vt))
  rw [dite_eq_left_of_eq_true (eq_true h), ← hinj _ _ (eq_of_heq h.choose_spec)]
end

/-- **The meaning and the implementation agree.** When `ceval` evaluates an expression `e` in a
store `σ`, the value is the denotation of the normal form of `elabAnnot e`, annotated with
`$Stamp → A` for each variable of sort `A`, in an environment `fv` where `x̂` at the stamp `t` is
the value `σ` gives `t.ident x`.

Premises: `e` has no binder whose type erases to `$Stamp` (`noStampBinder`); and at each read
`(t, x)` of `e` (`TypeCheck.annotReads`), the stamp name `t.ident x` has the sort of `x` (`hsort`)
and `fv` reads `x̂` at `t` as the value of `t.ident x` (`H`). They are asked only at the reads:
in the store of a Cortex state a stamp name that `e` does not read may hold a value of another
sort than its variable (a variable named `old y` is the entry name of `y` and may have another
sort than `y`). -/
theorem ceval_denote_elabAnnot (Γ : UnorderedProgram) (M : ModeledFactory Core.CoreLParams)
    (σ : ValStore Core.CoreLParams) (e : LocExpr) (he : LocExpr.noStampBinder Γ e)
    (hsort : ∀ t x, (t, x) ∈ TypeCheck.annotReads Γ e → σ.ann (t.ident x) = σ.ann x)
    (fv : FreeVarVal Core.CoreLParams M.model.tcInterp)
    (H : ∀ (x : Core.CoreIdent) (t : StateLabel) (A : LMonoTy),
      (t, x) ∈ TypeCheck.annotReads Γ e →
      (letI := M.model.allInhabited; σ.fvarVal M.model.tcInterp) (t.ident x)
          (A.substTyVars M.tyVarVal) =
        hatApp _ (vt := M.tyVarVal) (A := A) (fv x ((hatTy A).substTyVars M.tyVarVal))
          (stampVal _ M.model.opInterp M.tyVarVal t))
    {v : SemValue} (hv : ceval Γ M σ e = some v) :
    ∃ τ h, v = ⟨M.model.tcInterp, τ.substTyVars M.tyVarVal,
      LExpr.denote M.model.tcInterp M.model.opInterp fv M.tyVarVal .nil
        ((norm (LocExpr.elabAnnot Γ (fun _ => true) e)).annotateFvars (hatAnn σ.ann)) τ h⟩ := by
  rw [ceval_eq_elabAnnot Γ M σ e he] at hv
  obtain ⟨-, τ, hT, -, rfl⟩ := (LExpr.denoteEval_eq_some_iff (T := Core.CoreLParams)).mp hv
  have hs : stampedReads (norm (LocExpr.elabAnnot Γ (fun _ => true) e)) := by
    rw [norm_elabAnnot _ _ e he]; exact LocExpr.stampedReads_elabC Γ e 0 .current
  obtain ⟨hn, hs'⟩ := name_annotateFvars σ.ann _ hs hsort
  have hT' := hn ▸ hT
  obtain ⟨h, hd⟩ := denote_name _ _ _ fv _ _
    (fun x t A hm => H x t A (by rwa [stampReads_annotate _ _ hs] at hm)) hT' hs'
  refine ⟨τ, h, ?_⟩
  unfold LExpr.denoteEvalResult
  congr 1
  letI := M.model.allInhabited
  exact (denote_eqE _ _ _ _ _ hn.symm hT hT').trans (hd .nil)

/-- `ceval_denote_elabAnnot` in the stamp environment `hatVal` of the store, when distinct stamps
denote distinct values (`hinj`): then only the sort premise `hsort` at the reads of `e` stays. -/
theorem ceval_denote_elabAnnot_hatVal (Γ : UnorderedProgram) (M : ModeledFactory Core.CoreLParams)
    (σ : ValStore Core.CoreLParams) (e : LocExpr) (he : LocExpr.noStampBinder Γ e)
    (hsort : ∀ t x, (t, x) ∈ TypeCheck.annotReads Γ e → σ.ann (t.ident x) = σ.ann x)
    (hinj : ∀ t t', stampVal _ M.model.opInterp M.tyVarVal t =
      stampVal _ M.model.opInterp M.tyVarVal t' → t = t')
    {v : SemValue} (hv : ceval Γ M σ e = some v) :
    ∃ τ h, v = ⟨M.model.tcInterp, τ.substTyVars M.tyVarVal,
      LExpr.denote M.model.tcInterp M.model.opInterp
        (hatVal _ M.model.opInterp M.tyVarVal
          (letI := M.model.allInhabited; σ.fvarVal M.model.tcInterp)) M.tyVarVal .nil
        ((norm (LocExpr.elabAnnot Γ (fun _ => true) e)).annotateFvars (hatAnn σ.ann)) τ h⟩ :=
  ceval_denote_elabAnnot Γ M σ e he hsort _ (fun x t A _ => hatVal_spec _ _ _ _ hinj x t A) hv

end

end Cortex.Sem
