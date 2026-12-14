/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Program
public import Strata.Languages.Core.CoreOp
public import Strata.DL.Imperative.EvalContext
public import Strata.DL.Lambda.LExprWF
public import Strata.Transform.Simplify.Expr
public import Strata.Transform.ContextualRewrite.Engine
public import Strata.Languages.Core.Counterexample.Model

/-! # Model-search encodings of Core types

The model search (`VerifyOptions.modelSearch`) asks an undecided check again on its obligation
under a model-search encoding: some Core types are represented by others a solver can build
finite models of, and their operations are defined on the new representation. A
`ModelSearchEncoding` says how: the type map, the rules that define the operations (applied
bottom up by `Simplify.rewriteUp`), the facts that say which encoded values stand for values of
the original type (`wf`), and the helper functions the rules use, with their facts and
declarations.

An encoding is used only to find models: the encoded obligation need not be equivalent to the
original, only have a model for each of its counterexamples. The model search reports a model
only once the VC check of the original obligation confirms it.

The rewrite works on Core: `run` on expressions, `rewriteObligation` on an obligation, and
`rewriteDecls` on the program's declarations other than procedures. An operation of an encoded
type the rules do not define, or a function the program does not declare whose type mentions an
encoded type, makes the rewrite fail (`none`).

A quantifier over a type that holds an encoded type ranges over the encoded values that stand for
values of that type (`quantRule`), so that an axiom over the original type says nothing of encoded
values that stand for none.

Encoded values that stand for the same value need not be equal. An equality in an obligation's
goal or assumptions, outside binders, at a place where it can fail (`Polarity`) compares the
encoded values as the encoding says (`ModelSearchEncoding.extEq`): for sequences, in range.

A rule may use an argument more than once, and later steps read terms as trees. So before the
rewrite, outside binders, each compound argument of an operation of an encoded type, and each
compound side of an equality of an encoded type, gets a name: a fresh variable defined as that
subterm, one per distinct subterm (`nameObligation`; a partial A-normal form). A rewritten
expression whose tree exceeds a bound (`maxRewrittenSize`) is not asked, and a rule that lifts
an argument under a binder does not fire on an argument over the bound.

Obligations are encoded with the facts the encoding needs (`encodeObligation`); `encodeAll`
encodes a program's obligations and declarations.

Key definitions: `ModelSearchEncoding`, `ProgramInfo`, `Polarity`, `nameObligation`, `run`,
`rewriteObligation`, `rewriteDecls`, `encodeObligation`, `encodeAll`. -/

public section

namespace Core.ModelSearchEncoding.Build

open Lambda

/-! ## Building expressions -/

/-- The location of the expressions the rewrite builds. -/
def loc : ExprSourceLoc := ExprSourceLoc.synthesized "modelSearchEncoding"

/-- The operator `n` at type `ty`. -/
def op (n : String) (ty : LMonoTy) : Expression.Expr := .op loc ⟨n, ()⟩ (some ty)

def app (f : Expression.Expr) (args : List Expression.Expr) : Expression.Expr :=
  LExpr.mkApp loc f args

def int (n : Int) : Expression.Expr := .intConst loc n

/-- The function type from `tys` to `out`. -/
def arr (tys : List LMonoTy) (out : LMonoTy) : LMonoTy := LMonoTy.mkArrow' out tys
/-- `a && b`. -/
def bAnd (a b : Expression.Expr) : Expression.Expr :=
  app (op "Bool.And" (arr [.bool, .bool] .bool)) [a, b]
/-- `a ==> b`. -/
def bImplies (a b : Expression.Expr) : Expression.Expr :=
  app (op "Bool.Implies" (arr [.bool, .bool] .bool)) [a, b]

end Core.ModelSearchEncoding.Build

namespace Core.ModelSearchEncoding

open Lambda

/-! ## Encodings -/

/-- What the rewrite reads of the program: how it reads an operator's name, and the program's
    datatypes. `base` gives the function an operator names (a monomorphized copy's original, for
    instance), and `foreign` holds of an operator the rewrite cannot rewrite: one that is not an
    operation of an encoded type and names a function the program does not declare, such as a
    front end's, whose declared type mentions an encoded type. -/
structure ProgramInfo where
  base : String → String
  foreign : String → Bool
  /-- The program's datatypes. -/
  datatypes : List (LDatatype Unit) := []
  /-- The encoding's `ModelSearchEncoding.wf` at `datatypes`, built once for the program. -/
  wf : Bool → LMonoTy → Expression.Expr → Option Expression.Expr

end Core.ModelSearchEncoding

namespace Core

open Lambda ModelSearchEncoding ModelSearchEncoding.Build

/-- A model-search encoding of some Core types, the encoded types, by others: the encoded
    obligation has a model for each counterexample of the original, and need not be equivalent
    to it. The functions the encoding adds, its helpers, are declared once per key: for
    sequences, per element type. -/
structure ModelSearchEncoding where
  /-- `ty` with each encoded type replaced by its representation. -/
  encodeTy : LMonoTy → LMonoTy
  /-- Whether the type `ty` mentions an encoded type. -/
  mentions : LMonoTy → Bool
  /-- Whether the function named `n` is an operation of an encoded type, which the rules must
      define. -/
  isOp : String → Bool
  /-- The rules that define the operations and the literals of the encoded types on their
      representations, applied bottom up: each meets a node whose children are already
      rewritten, with the node's own type annotations as written. -/
  rules : ProgramInfo → List Simplify.NodeRule
  /-- The fact that the encoded value `x`, of the original type `ty`, stands for a value of `ty`,
      under the program's datatypes; without a quantifier when the flag is `false`. `none` when
      every encoded value does. Applied to the datatypes once per program (`ProgramInfo.wf`). -/
  wf : List (LDatatype Unit) → Bool → LMonoTy → Expression.Expr → Option Expression.Expr
  /-- Whether the type constructor named `n` is an encoded type the encoding represents by a
      value that holds an array. -/
  arrayType : String → Bool
  /-- The keys of the helpers that an expression with the type annotation `ty` uses. -/
  helperKeys : LMonoTy → List LMonoTy
  /-- The declarations of the helpers of the keys `ks`. -/
  helperDecls : List LMonoTy → List Decl
  /-- The facts that define the helpers applied in the rewritten expression `e`, each quantified
      over no array, and the keys of the applications those facts cannot be given for, which
      need `helperAxioms`. -/
  useFacts : Expression.Expr → List Expression.Expr × List LMonoTy
  /-- The keys of the helpers applied in the rewritten expression `e`. -/
  usedHelpers : Expression.Expr → List LMonoTy
  /-- The facts that define the helpers of the key `k` at every argument, with their names. -/
  helperAxioms : LMonoTy → List (String × Expression.Expr)
  /-- Whether a name in a model is one the encoding declares, not the program's. -/
  ownsName : String → Bool
  /-- An equality of the encoded values `x` and `y` of the original type `ty` that holds when the
      values they stand for are equal, whatever the encoded values hold beyond them; `none` to
      compare the encoded values. -/
  extEq : LMonoTy → Expression.Expr → Expression.Expr → Option Expression.Expr :=
    fun _ _ _ => none

end Core

namespace Core.ModelSearchEncoding

open Lambda Build

/-! ## The rewrite -/

variable (enc : ModelSearchEncoding)

/-- Whether a value of a type constructor named `n` is an array under the encoding `enc`: a map,
    or a value of an encoded type the encoding represents by arrays
    (`ModelSearchEncoding.arrayType`). -/
private def isArrayType (n : String) : Bool := n == "Map" || enc.arrayType n

/-- Whether the type `ty` itself is an array under the encoding `enc` (`isArrayType`). -/
private def isArrayTy : LMonoTy → Bool
  | .tcons n _ => isArrayType enc n
  | _ => false

/-- Whether a quantifier over a value of type `ty` is one over arrays under the encoding `enc`:
    `ty` holds an array (`isArrayTy`), itself, through its type arguments, or through a datatype
    of `holding`, the program's datatypes that hold one (`Core.datatypesHolding`). -/
private def quantifiesOverArrays (holding : Std.HashSet String) (ty : LMonoTy) : Bool :=
  LMonoTy.holdsIn (isArrayTy enc) holding ty

/-- Whether the expression `e` has a quantifier over a type that holds an array under the
    encoding `enc` (`quantifiesOverArrays`), with the datatypes `dts`, or over a type it does not
    annotate. -/
def overArrays (dts : List (LDatatype Unit)) : Expression.Expr → Bool :=
  let holding := Core.datatypesHolding (isArrayTy enc) dts
  LExpr.Traversal.quantifiesOver fun ty => (ty.map (quantifiesOverArrays enc holding)).getD true

/-- Where an expression sits in the query a check asks: where it holds (`pos`), where it fails
    (`neg`), or either (`both`). -/
inductive Polarity where
  | pos
  | neg
  | both
deriving BEq, Inhabited

/-- The polarity under a negation. -/
private def Polarity.flip : Polarity → Polarity
  | .pos => .neg
  | .neg => .pos
  | .both => .both

/-- The operator `markEqs` applies to the two sides of an equality that `extEqRule` gives as
    `ModelSearchEncoding.extEq`. -/
private def extEqMarker : String := "$__extEq"

/-- The type of `e` from the type annotation of its head: an annotated operator or free variable,
    an operator applied to all its arguments, or the `then` branch of an `ite`; else as
    `LExpr.typeCheck` gives it. -/
private def sideTy? : Expression.Expr → Option LMonoTy
  | .op _ _ (some ty) | .fvar _ _ (some ty) => some ty
  | .ite _ _ t _ => sideTy? t
  | e@(.app ..) =>
    match ContextualRewrite.spine? e [] with
    | some (.op _ _ (some ty), args) =>
      let parts := LMonoTy.destructArrow ty
      if parts.length == args.length + 1 then parts.getLast? else LExpr.typeCheck [] e
    | _ => LExpr.typeCheck [] e
  | e => LExpr.typeCheck [] e

/-- `e`, at the polarity `p`, with each equality outside binders whose sides have a type that
    mentions an encoded type, at the polarity `neg` or `both`, applied as `extEqMarker`. The
    polarity flips under `Bool.Not` and on the left of `Bool.Implies`, stays under `Bool.And`,
    `Bool.Or` and the branches of an `ite`, and is `both` anywhere else. An equality whose sides
    have no type (`sideTy?`) compares the encoded values. Where an equality holds,
    comparing the encoded values is stronger and keeps more of the solver's models; where it
    fails, values that stand for the same value need not compare equal. The VC check confirms
    every model either way. -/
private def markEqs (info : ProgramInfo) : Polarity → Expression.Expr → Expression.Expr
  | p, .eq m a b =>
    let (a', b') := (markEqs info .both a, markEqs info .both b)
    if p == .pos then .eq m a' b' else
    match sideTy? a with
    | some ty =>
      if enc.mentions ty then app (op extEqMarker (arr [ty, ty] .bool)) [a', b'] else .eq m a' b'
    | none => .eq m a' b'
  | p, .app m (.op mo n ty) x =>
    .app m (.op mo n ty) (markEqs info (if info.base n.name == "Bool.Not" then p.flip else .both) x)
  | p, .app m (.app m2 (.op mo n ty) y) x =>
    let f := info.base n.name
    let (py, px) := if f == "Bool.And" || f == "Bool.Or" then (p, p)
      else if f == "Bool.Implies" then (p.flip, p) else (.both, .both)
    .app m (.app m2 (.op mo n ty) (markEqs info py y)) (markEqs info px x)
  | _, .app m f x => .app m (markEqs info .both f) (markEqs info .both x)
  | p, .ite m c t f => .ite m (markEqs info .both c) (markEqs info p t) (markEqs info p f)
  | _, e => e

/-- The largest tree, in nodes, a rewritten expression may have (`run`), and an argument a rule
    lifts under a binder may have. -/
def maxRewrittenSize : Nat := 100000

/-- The rule for an equality `markEqs` marks, whose sides are already rewritten: its equality
    under the encoding (`ModelSearchEncoding.extEq`), else the comparison of the encoded values. -/
private def extEqRule : Simplify.NodeRule
  | .app _ (.app _ (.op _ n (some ty)) a) b =>
    if n.name != extEqMarker then none else
    -- `extEq` lifts its sides under a binder (`liftBVars`), which reads them as trees.
    if LExpr.sizeCached a > maxRewrittenSize || LExpr.sizeCached b > maxRewrittenSize then
      some (.eq loc a b) else
    match LMonoTy.destructArrow ty with
    | t :: _ => some ((enc.extEq t a b).getD (.eq loc a b))
    | [] => some (.eq loc a b)
  | _ => none

/-- The rule for a quantifier over a type that holds an encoded type: it ranges over the encoded
    values that stand for values of its type (`ModelSearchEncoding.wf`). -/
def quantRule (info : ProgramInfo) : Simplify.NodeRule
  | .quant m k n (some ty) tr b =>
    (info.wf true ty (.bvar loc 0)).map fun w =>
      .quant m k n (some ty) tr (match k with
        | .all => bImplies w b
        | .exist => bAnd w b)
  | _ => none

/-- `e` with every operation and literal of an encoded type defined on its representation
    (`Simplify.rewriteUp` with `ModelSearchEncoding.rules`), every quantifier over a type that
    holds an encoded type ranging over the values that stand for values of it (`quantRule`), every
    type annotation, triggers included, encoded (`replaceUserProvidedType` with
    `ModelSearchEncoding.encodeTy`), and its triggers that name such an operation dropped
    (`LExpr.dropTriggers`); with the keys of the helpers it uses. At the polarity `pol?`, an
    equality outside binders that can fail compares as `ModelSearchEncoding.extEq` says
    (`markEqs`, `extEqRule`). `none` when the rewritten tree has more than `maxRewrittenSize`
    nodes, or an operator is left that is an operation of an encoded type (one the rules do not
    define, or one without a type annotation) or `foreign` (`ProgramInfo`). -/
def run (info : ProgramInfo) (e : Expression.Expr) (pol? : Option Polarity := none) :
    Option (Expression.Expr × List LMonoTy) :=
  let isOp (n : String) := enc.isOp (info.base n)
  -- `Simplify.rewriteUp` does not rewrite triggers, and a trigger is a hint to the solver.
  let e := LExpr.dropTriggers (fun tr => (LExpr.getOps tr).any (isOp ·.name)) loc e
  let e := match pol? with
    | some p => markEqs enc info p e
    | none => e
  let e := (Simplify.rewriteUp (enc.rules info ++ [quantRule info, extEqRule enc]) none e).1
  -- The rewritten term shares its subterms; the steps below and the SMT encoder read it as a
  -- tree, so a tree above the bound is not asked (`LExpr.sizeCached` counts it in time linear
  -- in the shared term).
  if LExpr.sizeCached e > maxRewrittenSize then none else
  -- An operation can be left as an operator or as a free variable (a nullary one read as a
  -- constant).
  if ((LExpr.getOps e).map (·.name) ++ e.freeVars.map (·.1.name)).any fun n =>
      info.foreign n || isOp n then none
  else
    let e := LExpr.replaceUserProvidedType e enc.encodeTy
    some (e, (exprAnnotTys e).flatMap enc.helperKeys)

/-- The rewrite of a path-condition entry, with the helper keys it uses. -/
private def rewriteEntry (info : ProgramInfo) : Imperative.PathConditionEntry Expression →
    Option (Imperative.PathConditionEntry Expression × List LMonoTy)
  | .assumption l e md => do
    let (e, ks) ← run enc info e (some .pos); pure (.assumption l e md, ks)
  | .varDecl n ty .nondet => pure (.varDecl n (mapLTyTys enc.encodeTy ty) .nondet, [])
  | .varDecl n ty (.det e) => do
    let (e, ks) ← run enc info e (some .both)
    pure (.varDecl n (mapLTyTys enc.encodeTy ty) (.det e), ks)
  | .distinct l es => do
    let rs ← es.mapM (run enc info)
    pure (.distinct l (rs.map (·.1)), rs.flatMap (·.2))

/-- The prefix of the names `nameValues` gives. -/
private def valueNamePrefix : String := "$__msv."

/-- Whether `n` is a name `nameValues` gives. -/
def isValueName (n : String) : Bool := n.startsWith valueNamePrefix

/-- What naming has made so far: the next number, the definitions not yet placed, oldest first,
    and the name given to each term, by its hash (`LExpr.hashExpr`). -/
private structure NameState where
  next : Nat
  defs : Array (Imperative.PathConditionEntry Expression) := #[]
  names : Std.HashMap UInt64 (List (Expression.Expr × Expression.Expr)) := {}

/-- Whether the application `f` is headed by an operation of an encoded type. -/
private def encodedHead (info : ProgramInfo) : Expression.Expr → Bool
  | .app _ f _ => encodedHead info f
  | .op _ n _ | .fvar _ n _ => enc.isOp (info.base n.name)
  | _ => false

/-- `e` with each subterm a rule may copy replaced by a name, bottom up, so that a rule copies a
    variable, not a term. Such a subterm is an application or an `ite` outside binders, of a
    type (`sideTy?`) that is not a function type, that is an argument of an operation of an
    encoded type or a side of an equality whose type mentions an encoded type (`asArg` says
    that `e` is one). A name is a fresh variable (`valueNamePrefix`) defined as the subterm; an
    equal subterm, up to source locations, gets the same name. -/
private def nameValues (info : ProgramInfo) (asArg : Bool) :
    Expression.Expr → StateM NameState Expression.Expr
  | .app m f x => do
    let f' ← nameValues info false f
    let x' ← nameValues info (encodedHead enc info f) x
    name asArg (.app m f' x')
  | .ite m c t f => do
    name asArg (.ite m (← nameValues info false c) (← nameValues info false t)
      (← nameValues info false f))
  | .eq m a b => do
    let side := (sideTy? a).any enc.mentions
    pure (.eq m (← nameValues info side a) (← nameValues info side b))
  | e => pure e
where
  name (asArg : Bool) (e : Expression.Expr) : StateM NameState Expression.Expr := do
    if !asArg then return e
    let some ty := sideTy? e | return e
    if (LMonoTy.isArrow ty).isSome then return e
    let st ← get
    let h := LExpr.hashExpr e
    if let some (_, x) := (st.names.getD h []).find? (LExpr.beqIgnoringMetadataFast e ·.1) then
      return x
    let x : Expression.Expr := .fvar loc ⟨s!"{valueNamePrefix}{st.next}", ()⟩ (some ty)
    set { st with next := st.next + 1,
                  defs := st.defs.push (.varDecl ⟨s!"{valueNamePrefix}{st.next}", ()⟩
                    (.forAll [] ty) (.det e)),
                  names := st.names.insert h ((e, x) :: st.names.getD h []) }
    return x

/-- The first number from which the names `nameValues` gives draw none of the names `ob` declares
    or reads (`numberAfter`). -/
private def firstFreeValueNumber (ob : Imperative.ProofObligation Expression) : Nat :=
  let declared := ob.assumptions.flatten.filterMap fun
    | .varDecl n _ _ => some n.name
    | _ => none
  numberAfter (declared ++ (ProofObligation.getVars ob).map (·.1.name)) [valueNamePrefix]

/-- The obligation `ob` with the terms a rule may copy named (`nameValues`), numbered past the
    names `ob` already uses: each entry preceded, in its frame, by the definitions it reads, and
    the goal's definitions in a frame of their own, newest. A name is reused in later entries
    and frames, where its definition is in scope. -/
def nameObligation (info : ProgramInfo) (ob : Imperative.ProofObligation Expression) :
    Imperative.ProofObligation Expression :=
  let entry (e : Imperative.PathConditionEntry Expression) :
      StateM NameState (List (Imperative.PathConditionEntry Expression)) := do
    let e ← match e with
      | .assumption l x md => do pure (.assumption l (← nameValues enc info false x) md)
      | .varDecl n ty (.det x) => do pure (.varDecl n ty (.det (← nameValues enc info false x)))
      | .varDecl n ty .nondet => pure (.varDecl n ty .nondet)
      | .distinct l xs => do pure (.distinct l (← xs.mapM (nameValues enc info false)))
    let st ← get
    set { st with defs := #[] }
    pure (st.defs.toList ++ [e])
  let go : StateM NameState (Imperative.ProofObligation Expression) := do
    -- Frames are newest first; each is named from the oldest.
    let frames ← ob.assumptions.reverse.mapM fun frame => do
      pure (← frame.mapM entry).flatten
    let goal ← nameValues enc info false ob.obligation
    let defs := (← get).defs
    pure { ob with assumptions := (if defs.isEmpty then [] else [defs.toList]) ++ frames.reverse,
                   obligation := goal }
  go.run' { next := firstFreeValueNumber ob }

/-- The obligation `ob` encoded (`rewriteEntry`, `run`), with the helper keys it uses. Its
    assumptions hold in the query a check asks (`Polarity.pos`); its goal holds in one check and
    fails in the other, and the value of a definition is read either way (`Polarity.both`). -/
def rewriteObligation (info : ProgramInfo) (ob : Imperative.ProofObligation Expression) :
    Option (Imperative.ProofObligation Expression × List LMonoTy) := do
  let frames ← ob.assumptions.mapM fun frame => frame.mapM (rewriteEntry enc info)
  let (goal, ks) ← run enc info ob.obligation (some .both)
  pure ({ ob with assumptions := frames.map (·.map (·.1)), obligation := goal },
    ks ++ frames.flatMap (·.flatMap (·.2)))

/-- The rewrite of a function: its signature, body, axioms, preconditions and measure. -/
private def rewriteFunction (info : ProgramInfo) (f : Function) :
    Option (Function × List LMonoTy) := do
  let body ← f.body.mapM (run enc info)
  let axs ← f.axioms.mapM (run enc info)
  let pres ← f.preconditions.mapM fun pc => do
    let (e, ks) ← run enc info pc.expr; pure ({ pc with expr := e }, ks)
  let measure ← f.measure.mapM (run enc info)
  pure ({ f with inputs := f.inputs.map (fun (n, t) => (n, enc.encodeTy t)),
                 output := enc.encodeTy f.output,
                 body := body.map (·.1), axioms := axs.map (·.1),
                 preconditions := pres.map (·.1), measure := measure.map (·.1) },
    (body.map (·.2)).getD [] ++ axs.flatMap (·.2) ++ pres.flatMap (·.2) ++
      (measure.map (·.2)).getD [])

/-- The rewrite of a datatype: its field types. -/
private def rewriteDatatype (d : LDatatype Unit) : LDatatype Unit :=
  { d with constrs := d.constrs.map fun c =>
      { c with args := c.args.map fun (n, t) => (n, enc.encodeTy t) },
           constrs_ne := by simp [d.constrs_ne] }

/-- `f` with its signature encoded and nothing else: no body, axioms, preconditions, measure or
    attributes, and not recursive. The function is uninterpreted. -/
private def opaqueFunction (f : Function) : Function :=
  { f with inputs := f.inputs.map (fun (n, t) => (n, enc.encodeTy t)),
           output := enc.encodeTy f.output, isRecursive := false, attr := #[],
           body := none, axioms := [], preconditions := [], measure := none }

/-- The declarations of a program other than its procedures, encoded, and the helper keys they
    use. A declaration that does not rewrite (`run`) makes the result `none`, unless `weaken`
    holds: a function then keeps only its signature (`opaqueFunction`), and an axiom or a
    `distinct` declaration is left out. Weakening only allows more models, so it suits an
    encoding whose answers count for models only. Procedures are left out: the model search asks
    obligations, not procedures. -/
def rewriteDecls (info : ProgramInfo) (ds : List Decl) (weaken : Bool := false) :
    Option (List Decl × List LMonoTy) := do
  let function (f : Function) : Option (Function × List LMonoTy) :=
    match rewriteFunction enc info f with
    | some r => some r
    | none => if weaken then some (opaqueFunction enc f, []) else none
  let dropped {α : Type} (r : Option α) : Option (Option α) :=
    match r with
    | some a => some (some a)
    | none => if weaken then some none else none
  let rs ← ds.filterMapM fun d => match d with
    | .proc .. => pure none
    | .func f md => do let (f, ks) ← function f; pure (some (.func f md, ks))
    | .recFuncBlock fs md => do
      let rs ← fs.mapM function
      pure (some (.recFuncBlock (rs.map (·.1)) md, rs.flatMap (·.2)))
    | .ax a md => do
      let r ← dropped (run enc info a.e)
      pure (r.map fun (e, ks) => (.ax { a with e } md, ks))
    | .lemma .. => pure none
    | .distinct n es md => do
      let r ← dropped (es.mapM (run enc info))
      pure (r.map fun rs => (.distinct n (rs.map (·.1)) md, rs.flatMap (·.2)))
    | .type (.data ds) md => pure (some (.type (.data (ds.map (rewriteDatatype enc))) md, []))
    | .type t md => pure (some (.type t md, []))
  pure (rs.map (·.1), rs.flatMap (·.2))

/-- The expressions of the declarations `ds` (`Decl.ownExprs`) other than procedures and lemmas,
    which the encoded program does not hold. -/
def declExprs (ds : List Decl) : List Expression.Expr :=
  ds.flatMap fun
    | .proc .. | .lemma .. => []
    | d => d.ownExprs

/-- The keys of the helpers applied in the declarations `ds`: in a declaration, an application's
    arguments can read a function's parameters, so it gets `ModelSearchEncoding.helperAxioms`, not
    `ModelSearchEncoding.useFacts`. -/
def declAxiomKeys (ds : List Decl) : List LMonoTy :=
  (declExprs ds).flatMap enc.usedHelpers

/-! ## Encoding obligations -/

/-- The prefix of the labels of the facts that a value an encoded obligation reads stands for a
    value of its type (`ModelSearchEncoding.wf`). -/
private def wfLabelPrefix : String := "$__encWf_"

/-- The prefix of the labels of the facts that define the helpers an encoded obligation applies
    (`ModelSearchEncoding.useFacts`). -/
private def useLabelPrefix : String := "$__encUse_"

/-- The obligation `ob` under the encoding `enc` (`rewriteObligation`), with the helper keys it
    uses and whether it needs the facts quantified over the encoded values, and with three kinds
    of facts assumed:
    - each value it reads stands for a value of its type (`ModelSearchEncoding.wf`, without
      quantifiers);
    - the facts that define the helpers it applies (`ModelSearchEncoding.useFacts`);
    - the facts that define the helpers at every argument (`ModelSearchEncoding.helperAxioms`), at
      the keys `declKeys` and at those of its applications `useFacts` cannot be given for.
    `none` when no expression of `ob` mentions an encoded type, or the rewrite does not apply. -/
def encodeObligation (info : ProgramInfo) (declKeys : List LMonoTy)
    (ob : Imperative.ProofObligation Expression) :
    Option (Imperative.ProofObligation Expression × List LMonoTy × Bool) := do
  let mentions (e : Expression.Expr) := !LExpr.allUserProvidedTypes e fun t => !enc.mentions t
  if !(ProofObligation.exprs ob).any mentions then none
  let (ob', ks) ← rewriteObligation enc info (nameObligation enc info ob)
  let facts := (obligationReadVars ob).filterMap fun (n, ty) =>
    let x := .fvar loc n (some (enc.encodeTy ty))
    -- Without a quantifier: one over a map's values gives the solver maps it builds as
    -- functions, which do not read back as map literals.
    (info.wf false ty x).map fun w =>
      Imperative.PathConditionEntry.assumption s!"{wfLabelPrefix}{n.name}" w default
  let exprs := ProofObligation.exprs ob'
  let uses := exprs.map enc.useFacts
  let useFacts := (uses.flatMap (·.1)).eraseDups.zipIdx.map fun (f, k) =>
    Imperative.PathConditionEntry.assumption s!"{useLabelPrefix}{k}" f default
  let quantified := uses.flatMap (·.2)
  let axiomKeys := (declKeys ++ quantified).eraseDups
  let axioms := (axiomKeys.flatMap enc.helperAxioms).map
    fun (n, f) => Imperative.PathConditionEntry.assumption n f default
  -- In a frame of their own, newest, after the definitions they read.
  pure ({ ob' with assumptions := (facts ++ useFacts ++ axioms) :: ob'.assumptions }, ks,
    !axiomKeys.isEmpty)

/-- The obligations `obs` of a program with the declarations `ds` under the encoding `enc`: the
    program's declarations other than procedures encoded (`rewriteDecls`), after the declarations
    of the helpers the encoded obligations use (`ModelSearchEncoding.helperDecls`), and each
    obligation encoded (`encodeObligation`), `none` where it is not. Unless `askArrays` holds, an
    obligation is not encoded when it, or a declaration of `ds`, quantifies over a type that holds
    a map or an encoded type represented by arrays, or over a type it does not annotate
    (`overArrays`), or when it needs the facts quantified over the encoded values. With `weaken`,
    a declaration that does not rewrite is weakened (`rewriteDecls`). `none` when no obligation
    is encoded or the declarations do not rewrite. -/
def encodeAll (info : ProgramInfo) (ds : List Decl) (askArrays : Bool)
    (obs : Array (Imperative.ProofObligation Expression)) (weaken : Bool := false) :
    Option (List Decl × Array (Option (Imperative.ProofObligation Expression))) := do
  let over := overArrays enc info.datatypes
  if !askArrays && (declExprs ds).any over then none
  let (decls, ks) ← rewriteDecls enc info ds weaken
  let declKeys := declAxiomKeys enc decls
  let encoded := obs.map fun ob =>
    if !askArrays && (ProofObligation.exprs ob).any over then none else
    (encodeObligation enc info declKeys ob).filter fun (_, _, needsAxioms) =>
      askArrays || !needsAxioms
  if encoded.all (·.isNone) then none
  let ks := ks ++ encoded.toList.flatMap fun c => (c.map (·.2.1)).getD []
  pure (enc.helperDecls ks ++ decls, encoded.map (·.map (·.1)))

end Core.ModelSearchEncoding

end -- public section
