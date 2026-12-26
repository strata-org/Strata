/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataLaurel.Implementation.FunctionalRewrite
public import StrataLaurel.Implementation.MapStmtExpr
public import StrataLaurel.Implementation.SemanticModel
public import StrataLaurel.Implementation.LaurelAST

namespace Cortex.FunctionalizeCortex

open Strata Strata.Laurel

public section

structure Obligation where
  guards : List (StmtExprMd × Bool)
  cond : StmtExprMd
  summary : Option String
  site : StmtExprMd

structure Contract where
  expr : StmtExprMd
  obligations : List Obligation

private structure Ctx where
  model : SemanticModel
  prelude : Std.HashSet String
  twins : Std.HashSet String := {}
  twinObligations : Std.HashMap String (List Obligation) := {}
  guards : List (StmtExprMd × Bool) := []
  obligations : Array Obligation := #[]
  binders : Nat := 0
  /-- Whether the expression being rewritten sits under an `old`. -/
  underOld : Bool := false

private abbrev M := StateT Ctx (Except Message)

private def fail {α : Type} (src : FileRange) (msg : String) : M α :=
  throw (diagnosticFromSource src msg .userError)

/-- `e` under an `old` when the expression being rewritten sits under one, so that a guard or an
obligation read there is evaluated in the state the `old` reads. -/
private def atOld (e : StmtExprMd) : M StmtExprMd := do
  return if (← get).underOld then ⟨.Old e none, e.source⟩ else e

private def withGuard {α : Type} (g : StmtExprMd) (pol : Bool) (act : M α) : M α := do
  let saved := (← get).guards
  let g ← atOld g
  modify fun s => { s with guards := s.guards ++ [(g, pol)] }
  let r ← act
  modify fun s => { s with guards := saved }
  return r

private def substParams (σ : List (Nat × StmtExprMd)) (e : StmtExprMd) : StmtExprMd :=
  mapStmtExpr (fun n => match n.val with
    | .Var (.Local i) => match i.uniqueId with
      | some id => (σ.lookup id).getD n
      | none => n
    | _ => n) e

private def localNames (e : StmtExprMd) : List String :=
  collectStmtExprList (fun n => match n.val with
    | .Var (.Local i) => [i.text]
    | .Quantifier _ p _ _ => [p.name.text]
    | _ => []) e

private partial def substNames (σ : List (String × StmtExprMd)) (e : StmtExprMd) : StmtExprMd :=
  if σ.isEmpty then e else
  mapStmtExprPrePostM (m := Id)
    (fun n => match n.val with
      | .Quantifier mode p trigger body =>
        let σ' := σ.filter (·.1 != p.name.text)
        let x := p.name.text
        if σ'.any (fun (_, v) => (localNames v).contains x) then
          let taken := localNames n ++ σ'.flatMap (fun (y, v) => y :: localNames v)
          let fresh := (List.range (taken.length + 1)).map (fun k => s!"{x}${k}")
            |>.find? (!taken.contains ·) |>.getD s!"{x}${taken.length}"
          let p' := { p with name := { p.name with text := fresh } }
          let ren := [(x, (⟨.Var (.Local p'.name), p.name.source⟩ : StmtExprMd))]
          let rename (t : StmtExprMd) : StmtExprMd := substNames σ' (substNames ren t)
          some ⟨.Quantifier mode p' (trigger.map rename) (rename body), n.source⟩
        else
          some ⟨.Quantifier mode p (trigger.map (substNames σ')) (substNames σ' body), n.source⟩
      | _ => none)
    (fun n => match n.val with
      | .Var (.Local i) => (σ.lookup i.text).getD n
      | _ => n) e

private def discardName : String := "$discard"

private def usesName (x : String) (stmts : List StmtExprMd) : Bool :=
  stmts.any fun s => (collectStmtExprList (fun n => match n.val with
    | .Var (.Local i) => [i.text]
    | _ => []) s).contains x

private def inlineBlock (stmts : List StmtExprMd) :
    List StmtExprMd × List (String × StmtExprMd) × List StmtExprMd :=
  stmts.zipIdx.foldl (fun (acc, σ, dropped) (s, k) =>
    match s.val with
    | .Assign [⟨.Declare p, _⟩] v =>
      let v' := substNames σ v
      let dropped := if usesName p.name.text (stmts.drop (k + 1)) then dropped else dropped ++ [v']
      (acc, (p.name.text, v') :: σ, dropped)
    | _ => (acc ++ [substNames σ s], σ, dropped)) ([], [], [])

private def inlineDeclarations (e : StmtExprMd) : StmtExprMd :=
  mapStmtExpr (fun n => match n.val with
    | .Block stmts none [] none =>
      let (rest, _, dropped) := inlineBlock stmts
      match rest with
      | [single] =>
        dropped.foldr (fun v acc => ⟨.Call none ⟨discardName, none, v.source⟩ [v, acc] [], n.source⟩)
          { single with source := n.source }
      | rest => { n with val := .Block (dropped ++ rest) none [] none }
    | _ => n) e

private def wrapperBody (b : StmtExprMd) : Option StmtExprMd :=
  match b with
  | ⟨.Return [e], _⟩ => some e
  | ⟨.Block [s] _ _ _, _⟩ => wrapperBody s
  | ⟨.Block .., _⟩ | ⟨.Return _, _⟩ | ⟨.Assign .., _⟩ | ⟨.IfThenElse _ _ none, _⟩ | ⟨.While .., _⟩ => none
  | ⟨.IfThenElse c t (some f), src⟩ => do
    let t' ← wrapperBody t
    let f' ← wrapperBody f
    some ⟨.IfThenElse c t' (some f'), src⟩
  | _ => some b

private def declsThenReturn (b : StmtExprMd) : Option StmtExprMd :=
  match b with
  | ⟨.Block [single] _ _ _, _⟩ => declsThenReturn single
  | ⟨.Block stmts _ [] none, src⟩ =>
    match stmts.getLast? with
    | some ⟨.Return [e], _⟩ =>
      let decls := stmts.dropLast
      if decls.all (fun s => s.val matches .Assign [⟨.Declare _, _⟩] _) then
        some (inlineDeclarations ⟨.Block (decls ++ [e]) none [] none, src⟩)
      else none
    | _ => none
  | _ => none

private def calleeProcedure (model : SemanticModel) (callee : Identifier) :
    Option Strata.Laurel.Procedure :=
  match model.get? callee with
  | some (.staticProcedure p) => some p
  | _ => none

private def isShortCircuit (name : String) : Option Bool :=
  match Operation.ofWrapperName? name with
  | some .AndThen | some .Implies => some true
  | some .OrElse => some false
  | _ => none

private def recordObligations (p : Strata.Laurel.Procedure) (args : List StmtExprMd)
    (site : StmtExprMd) : M Unit := do
  let σ := (p.inputs.zip args).filterMap fun (prm, a) => prm.name.uniqueId.map (·, a)
  for c in p.preconditions do
    if c.mode == .Assume then continue
    if (← get).binders > 0 then
      fail site.source s!"a call of '{p.name.text}', which has preconditions, under a quantifier in a contract"
    let obligation : Obligation :=
      { guards := (← get).guards, cond := ← atOld (substParams σ c.condition), summary := c.summary,
        site }
    modify fun s => { s with obligations := s.obligations.push obligation }
  for ob in (← get).twinObligations.getD p.name.text [] do
    if (← get).binders > 0 then
      fail site.source s!"a call of '{p.name.text}', whose body has well-definedness obligations, under a quantifier in a contract"
    let guards := (← get).guards ++
      (← ob.guards.mapM fun (g, pol) => return (← atOld (substParams σ g), pol))
    let cond ← atOld (substParams σ ob.cond)
    modify fun s => { s with obligations := s.obligations.push { ob with guards, cond, site } }

private partial def go (fuel : Nat) (e : StmtExprMd) : M StmtExprMd :=
  mapStmtExprPrePostM (pre fuel) (post fuel) e
where
  pre (fuel : Nat) (e : StmtExprMd) : M (Option StmtExprMd) := do
    match e.val with
    | .IfThenElse c t f =>
      let c' ← go fuel c
      let t' ← withGuard c' true (go fuel t)
      let f' ← match f with
        | some f => some <$> withGuard c' false (go fuel f)
        | none => pure none
      return some ⟨.IfThenElse c' t' f', e.source⟩
    | .Call none callee [a, b] targs =>
      match isShortCircuit callee.text with
      | some pol =>
        let a' ← go fuel a
        let b' ← withGuard a' pol (go fuel b)
        return some ⟨.Call none callee [a', b'] targs, e.source⟩
      | none => return none
    | .Old v none =>
      let saved := (← get).underOld
      modify fun s => { s with underOld := true }
      let v' ← go fuel v
      modify fun s => { s with underOld := saved }
      return some ⟨.Old v' none, e.source⟩
    | .Quantifier mode param trigger body =>
      modify fun s => { s with binders := s.binders + 1 }
      let trigger' ← trigger.mapM (go fuel)
      let body' ← go fuel body
      modify fun s => { s with binders := s.binders - 1 }
      return some ⟨.Quantifier mode param trigger' body', e.source⟩
    | _ => return none
  post (fuel : Nat) (e : StmtExprMd) : M StmtExprMd := do
    match e.val with
    | .Call none callee args _ =>
      if callee.text == discardName then return args.getD 1 e else
      let ctx ← get
      match calleeProcedure ctx.model callee with
      | none => return e
      | some p =>
        if ctx.prelude.contains p.name.text || ctx.twins.contains p.name.text then
          recordObligations p args e
          return e
        let pureBody (b : StmtExprMd) : Option StmtExprMd := (wrapperBody b).orElse fun _ => declsThenReturn b
        let body? := match p.body with
          | .Transparent b => pureBody b
          | .Opaque _ (some b) _ => pureBody b
          | _ => none
        match body? with
        | none =>
          fail e.source s!"a call of procedure '{p.name.text}' in a contract has no pure form: its body is not a single returned expression"
        | some b =>
          if fuel == 0 then
            fail e.source s!"the call of procedure '{p.name.text}' in a contract nests too deeply"
          recordObligations p args e
          let σ := (p.inputs.zip args).filterMap fun (prm, a) => prm.name.uniqueId.map (·, a)
          go (fuel - 1) { substParams σ b with source := e.source }
    | _ => return e

private partial def restoreIn (env : List (String × Identifier)) (e : StmtExprMd) : StmtExprMd :=
  mapStmtExprPrePostM (m := Id)
    (fun n => match n.val with
      | .Quantifier mode p trigger body =>
        let env' := (p.name.text, p.name) :: env
        some ⟨.Quantifier mode p (trigger.map (restoreIn env')) (restoreIn env' body), n.source⟩
      | _ => none)
    (fun n => match n.val with
      | .Var (.Local i) =>
        if i.uniqueId.isSome then n else
        match env.lookup i.text with
        | some o => { n with val := .Var (.Local o) }
        | none => n
      | _ => n) e

private partial def freeUses (bound : List String) (e : StmtExprMd) : List (String × Identifier) :=
  let (_, out) := (mapStmtExprPrePostM (m := StateM (List (String × Identifier)))
    (fun n => match n.val with
      | .Quantifier _ p trigger body => do
        let bound' := p.name.text :: bound
        for x in (trigger.map (freeUses bound')).getD [] ++ freeUses bound' body do
          modify (· ++ [x])
        pure (some n)
      | _ => pure none)
    (fun n => do
      match n.val with
      | .Var (.Local i) =>
        if i.uniqueId.isSome && !bound.contains i.text then modify (· ++ [(i.text, i)])
      | _ => pure ()
      pure n) e).run []
  out

private def restoreFreeIds (orig : StmtExprMd) (e : StmtExprMd) : StmtExprMd :=
  let declared : List String := collectStmtExprList (fun n => match n.val with
    | .Assign [⟨.Declare p, _⟩] _ => [p.name.text]
    | _ => []) orig
  let free : List (String × Identifier) := (freeUses [] orig).filter fun (x, _) => !declared.contains x
  restoreIn free e

private def bodyExprLimit : Nat := 10000

private partial def bodyExpr (stmts : List StmtExprMd) : StateT Nat (Except String) StmtExprMd := do
  let spent ← get
  if spent > bodyExprLimit then
    throw "its body has so many conditionals that falling through them copies the rest of the body too many times"
  set (spent + 1)
  match stmts with
  | [] => throw "a path through the body does not return"
  | s :: rest =>
    match s.val with
    | .Return [e] => pure e
    | .Assert .. => throw "its body has an assert, which has no functional form"
    | .Assume .. => bodyExpr rest
    | .Assign [⟨.Declare _, _⟩] _ => do
      let k ← bodyExpr rest
      pure ⟨.Block [s, k] none [] none, s.source⟩
    | .IfThenElse c t f => do
      let branch (b : StmtExprMd) : List StmtExprMd := match b.val with
        | .Block ss none _ _ => ss ++ rest
        | _ => b :: rest
      let t' ← bodyExpr (branch t)
      let f' ← bodyExpr (match f with | some f => branch f | none => rest)
      pure ⟨.IfThenElse c t' (some f'), s.source⟩
    | .Block ss none [] none => bodyExpr (ss ++ rest)
    | _ => throw "its body has a statement that has no functional form"

def functionalizeBody (model : SemanticModel) (prelude twins : Std.HashSet String)
    (twinObligations : Std.HashMap String (List Obligation)) (body : StmtExprMd) :
    Except String (StmtExprMd × List Obligation) := do
  let stmts := match body.val with
    | .Block ss none [] none => ss
    | _ => [body]
  let e := inlineDeclarations (← (bodyExpr stmts).run' 0)
  let ctx : Ctx := { model, prelude, twins, twinObligations }
  match (go 8 e).run ctx with
  | .ok (expr, st) => pure (expr, st.obligations.toList)
  | .error d => throw d.message

def functionalize (model : SemanticModel) (prelude : Std.HashSet String) (what : String)
    (e : StmtExprMd) (twins : Std.HashSet String := {})
    (twinObligations : Std.HashMap String (List Obligation) := {}) : Except Message Contract := do
  let spec ← functionalizeSpec model e what
  let spec := restoreFreeIds e (inlineDeclarations spec)
  let ctx : Ctx := { model, prelude, twins, twinObligations }
  let (expr, st) ← (go 8 spec).run ctx
  return { expr, obligations := st.obligations.toList }

end

end Cortex.FunctionalizeCortex
