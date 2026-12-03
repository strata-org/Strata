/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.DL.Lambda
meta import Strata.DL.Lambda.IntBoolFactory
meta import Strata.DL.Lambda.TypeFactory

/-!
# TypeFactory Tests

Unit tests for datatype-generated functions (constructors, eliminators,
testers, destructors) via Lambda's `typeCheckAndPartialEval`. Also
includes typing tests not expressible in concrete syntax (e.g. duplicate
constructor names, empty mutual blocks, constructor clashes with built-in
functions).
-/

---------------------------------------------------------------------

meta section
namespace Lambda

open Std (ToFormat Format format)
open LExpr LTy

private abbrev TestParams : LExprParams := ⟨Unit, Unit⟩

private instance : Coe String TestParams.Identifier where
  coe s := Identifier.mk s ()

private def absMulti' (n: Nat) (body: LExpr TestParams.mono) : LExpr TestParams.mono :=
  List.foldr (fun _ e => .abs () "" .none e) body (List.range n)

/-- The body of the tester of `c`, a constructor of the datatype `d` of `block`, as generated. -/
private def testerBody (block : MutualDatatype Unit) (d : LDatatype Unit) (c : LConstr Unit) :
    Format :=
  match (testerFunc (T := TestParams) block d c ()).body with
  | some b => format b
  | none => "none"

/-
We write the tests as pattern matches, even though we use eliminators
-/

-- Test 1: Enum

/-
type day = Su | M | T | W | Th | F | Sa

match W with
| Su => 0
| M => 1
| T => 2
| W => 3
| Th => 4
| F => 5
| Sa => 6
end ==> 3

-/

def weekTy : LDatatype Unit := {name := "Day", typeArgs := [], constrs := List.map (fun (x: String) => {name := x, args := [], testerName := "Day$is" ++ x}) ["Su", "M", "T", "W", "Th", "F", "Sa"], constrs_ne := rfl}

/--
info: Annotated expression:
((~Day$Elim : (arrow Day (arrow int (arrow int (arrow int (arrow int (arrow int (arrow int (arrow int int)))))))))
 (~W : Day)
 #0
 #1
 #2
 #3
 #4
 #5
 #6)

---
info: #3
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[weekTy]]  (Factory.default : @Factory TestParams) ((LExpr.op () ("Day$Elim" : TestParams.Identifier) .none).mkApp () (.op () ("W" : TestParams.Identifier) (.some (.tcons "Day" [])) :: (List.range 7).map (intConst () ∘ Int.ofNat)))


/--
info: Annotated expression:
((~Day$isW : (arrow Day bool)) (~W : Day))

---
info: #true
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[weekTy]] (Factory.default : @Factory TestParams)
    ((LExpr.op () ("Day$isW" : TestParams.Identifier) .none).mkApp () [.op () ("W" : TestParams.Identifier) (.some (.tcons "Day" []))])

/--
info: Annotated expression:
((~Day$isW : (arrow Day bool)) (~M : Day))

---
info: #false
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[weekTy]] (Factory.default : @Factory TestParams)
    ((LExpr.op () ("Day$isW" : TestParams.Identifier) .none).mkApp () [.op () ("M" : TestParams.Identifier) (.some (.tcons "Day" []))])


-- Test 2: Polymorphic tuples

/-
type Tup a b = Prod a b

fst e = match e with | (x, y) => x
snd e = match e with | (x, y) => y

fst (3, "a") ==> 3
snd (3, "a") ==> "a"
fst (snd ("a", (1, "b"))) ==> 1

-/

def tupTy : LDatatype Unit := {name := "Tup", typeArgs := ["a", "b"], constrs := [{name := "Prod", args := [("x", .ftvar "a"), ("y", .ftvar "b")], testerName := "Tup$isProd"}], constrs_ne := rfl}

def fst (e: LExpr TestParams.mono) := (LExpr.op () ("Tup$Elim" : TestParams.Identifier) .none).mkApp () [e, .abs () "" .none (.abs () "" .none (.bvar () 1))]

def snd (e: LExpr TestParams.mono) := (LExpr.op () ("Tup$Elim" : TestParams.Identifier) .none).mkApp () [e, .abs () "" .none (.abs () "" .none (.bvar () 0))]

def prod (e1 e2: LExpr TestParams.mono) : LExpr TestParams.mono := (LExpr.op () ("Prod" : TestParams.Identifier) .none).mkApp () [e1, e2]

/--
info: Annotated expression:
((~Tup$Elim : (arrow (Tup int string) (arrow (arrow int (arrow string int)) int)))
 ((~Prod : (arrow int (arrow string (Tup int string)))) #3 #a)
 (λ (bvar:int) (λ (bvar:string) %1)))

---
info: #3
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[tupTy]]  Factory.default (fst (prod (intConst () 3) (strConst! () "a")))

/--
info: Annotated expression:
((~Tup$Elim : (arrow (Tup int string) (arrow (arrow int (arrow string string)) string)))
 ((~Prod : (arrow int (arrow string (Tup int string)))) #3 #a)
 (λ (bvar:int) (λ (bvar:string) %0)))

---
info: #a
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[tupTy]]  Factory.default (snd (prod (intConst () 3) (strConst! () "a")))


/--
info: Annotated expression:
((~Tup$Elim : (arrow (Tup int string) (arrow (arrow int (arrow string int)) int)))
 ((~Tup$Elim : (arrow (Tup string (Tup int string)) (arrow (arrow string (arrow (Tup int string) (Tup int string))) (Tup int string))))
  ((~Prod : (arrow string (arrow (Tup int string) (Tup string (Tup int string)))))
   #a
   ((~Prod : (arrow int (arrow string (Tup int string)))) #1 #b))
  (λ (bvar:string) (λ (bvar:(Tup int string)) %0)))
 (λ (bvar:int) (λ (bvar:string) %1)))

---
info: #1
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[tupTy]]  Factory.default (fst (snd (prod (strConst! () "a") (prod (intConst () 1) (strConst! () "b")))))


-- Test 3: Polymorphic Lists

/-
type List a = | Nil | Cons a (List a)

match Nil with | Nil => 1 | Cons _ _ => 0 end ==> 1
match [2] with | Nil => 0 | Cons x _ => x end ==> 2

-/

def nilConstr : LConstr Unit := {name := "Nil", args := [], testerName := "isNil"}
def consConstr : LConstr Unit := {name := "Cons", args := [("hd", .ftvar "a"), ("tl", .tcons "List" [.ftvar "a"])], testerName:= "isCons"}
def listTy : LDatatype Unit := {name := "List", typeArgs := ["a"], constrs := [nilConstr, consConstr], constrs_ne := rfl}

-- Syntactic sugar
def cons (e1 e2: LExpr TestParams.mono) : LExpr TestParams.mono := .app () (.app () (.op () ("Cons" : TestParams.Identifier) .none) e1) e2
def nil : LExpr TestParams.mono := .op () ("Nil" : TestParams.Identifier) .none

def listExpr (l: List (LExpr TestParams.mono)) : LExpr TestParams.mono :=
  List.foldr cons nil l

/--
info: Annotated expression:
((~List$Elim : (arrow (List $__ty5) (arrow int (arrow (arrow $__ty5 (arrow (List $__ty5) (arrow int int))) int))))
 (~Nil : (List $__ty5))
 #1
 (λ (bvar:$__ty5) (λ (bvar:(List $__ty5)) (λ (bvar:int) #1))))

---
info: #1
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[listTy]]  (Factory.default : @Factory TestParams) ((LExpr.op () ("List$Elim" : TestParams.Identifier) .none).mkApp () [nil, (intConst () 1), .abs () "" .none (.abs () "" .none (.abs () "" .none (intConst () 1)))])

-- Test: elim(cons 1 nil, 0, fun x y => x) -> (fun x y => x) 1 nil



/--
info: Annotated expression:
((~List$Elim : (arrow (List int) (arrow int (arrow (arrow int (arrow (List int) (arrow int int))) int))))
 ((~Cons : (arrow int (arrow (List int) (List int)))) #2 (~Nil : (List int)))
 #0
 (λ (bvar:int) (λ (bvar:(List int)) (λ (bvar:int) %2))))

---
info: #2
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[listTy]]  (Factory.default : @Factory TestParams) ((LExpr.op () ("List$Elim" : TestParams.Identifier) .none).mkApp () [listExpr [intConst () 2], intConst () 0, .abs () "" .none (.abs () "" .none (.abs () "" .none (bvar () 2)))])

-- Test testers (isNil and isCons)

/--
info: Annotated expression:
((~isNil : (arrow (List $__ty1) bool)) (~Nil : (List $__ty1)))

---
info: #true
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[listTy]]  (Factory.default : @Factory TestParams)
  ((LExpr.op () ("isNil" : TestParams.Identifier) .none).mkApp () [nil])

/--
info: Annotated expression:
((~isNil : (arrow (List int) bool)) ((~Cons : (arrow int (arrow (List int) (List int)))) #1 (~Nil : (List int))))

---
info: #false
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[listTy]]  (Factory.default : @Factory TestParams)
  ((LExpr.op () ("isNil" : TestParams.Identifier) .none).mkApp () [cons (intConst () 1) nil])

/--
info: Annotated expression:
((~isCons : (arrow (List $__ty1) bool)) (~Nil : (List $__ty1)))

---
info: #false
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[listTy]]  (Factory.default : @Factory TestParams)
  ((LExpr.op () ("isCons" : TestParams.Identifier) .none).mkApp () [nil])

/--
info: Annotated expression:
((~isCons : (arrow (List int) bool)) ((~Cons : (arrow int (arrow (List int) (List int)))) #1 (~Nil : (List int))))

---
info: #true
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[listTy]]  (Factory.default : @Factory TestParams)
  ((LExpr.op () ("isCons" : TestParams.Identifier) .none).mkApp () [cons (intConst () 1) nil])

-- The generated body of `isCons`: the eliminator, at the instance of its type whose result type
-- is `bool`, applied to the input and to one constant case function per constructor.
/--
info: ((~List$Elim : (arrow (List a) (arrow bool (arrow (arrow a (arrow (List a) (arrow bool bool))) bool))))
 ($__tvar0 : (List a))
 #false
 (λ (bvar:a) (λ (bvar:(List a)) (λ (bvar:bool) #true))))
-/
#guard_msgs in
#eval testerBody [listTy] listTy consConstr

-- But a non-value should NOT reduce

def ex_list : LFunc TestParams :=
  {name := "l", inputs := [], output := (.tcons "List" [.int])}

/-- info: Annotated expression:
((~isCons : (arrow (List int) bool)) (~l : (List int)))

---
info: ((~isCons : (arrow (List int) bool)) (~l : (List int)))
-/
#guard_msgs in
#eval format $ do
  let f ← ((Factory.default : Factory TestParams).tryPush ex_list)
  (typeCheckAndPartialEval (T:=TestParams) #[[listTy]] f
  ((LExpr.op () ("isCons" : TestParams.Identifier) (some (LMonoTy.arrow (.tcons "List" [.int]) .bool))).mkApp () [.op () "l" .none]))

-- Test destructors

/--
info: Annotated expression:
((~List..hd : (arrow (List int) int)) ((~Cons : (arrow int (arrow (List int) (List int)))) #1 (~Nil : (List int))))

---
info: #1
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[listTy]]  (Factory.default : @Factory TestParams)
  ((LExpr.op () ("List..hd" : TestParams.Identifier) .none).mkApp () [cons (intConst () 1) nil])

/--
info: Annotated expression:
((~List..tl : (arrow (List int) (List int)))
 ((~Cons : (arrow int (arrow (List int) (List int))))
  #1
  ((~Cons : (arrow int (arrow (List int) (List int)))) #2 (~Nil : (List int)))))

---
info: ((~Cons : (arrow int (arrow (List int) (List int)))) #2 (~Nil : (List int)))
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[listTy]]  (Factory.default : @Factory TestParams)
  ((LExpr.op () ("List..tl" : TestParams.Identifier) .none).mkApp () [cons (intConst () 1) (cons (intConst () 2) nil)])

-- Destructor does not evaluate on a different constructor

/--
info: Annotated expression: ((~List..tl : (arrow (List $__ty1) (List $__ty1))) (~Nil : (List $__ty1)))

---
info: ((~List..tl : (arrow (List $__ty1) (List $__ty1))) (~Nil : (List $__ty1)))-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[listTy]]  (Factory.default : @Factory TestParams)
  ((LExpr.op () ("List..tl" : TestParams.Identifier) .none).mkApp () [nil])

-- A safe destructor carries its tester as a precondition only when the tester can fail.
-- Each entry below is one constructor's safe destructors, and each of those its
-- preconditions.

/-- info: [[[], []]] -/
#guard_msgs in
#eval format $ tupTy.constrs.map fun c =>
  (destructorFuncs (T := TestParams) tupTy c).map fun f => f.preconditions.map (·.expr)

/--
info: [[],
 [[((~isCons : (arrow (List a) bool)) ($__tvar0 : (List a)))],
  [((~isCons : (arrow (List a) bool)) ($__tvar0 : (List a)))]]]
-/
#guard_msgs in
#eval format $ listTy.constrs.map fun c =>
  (destructorFuncs (T := TestParams) listTy c).map fun f => f.preconditions.map (·.expr)


-- Test 4: Multiple types and Factories

/-
match [(3, "a"), (4, "b")] with
| (x1, y1) :: (x2, y2) :: _ => x1 + x2
| (x, y) :: nil => 1
| nil => 0
end ==> 7
-/

def addOp (e1 e2: LExpr TestParams.mono) : LExpr TestParams.mono := .app () (.app () (.op () ("Int.Add" : TestParams.Identifier) .none) e1) e2

/--
info: Annotated expression:
((~List$Elim : (arrow (List (Tup int string)) (arrow int (arrow (arrow (Tup int string) (arrow (List (Tup int string)) (arrow int int))) int))))
 ((~Cons : (arrow (Tup int string) (arrow (List (Tup int string)) (List (Tup int string)))))
  ((~Prod : (arrow int (arrow string (Tup int string)))) #3 #a)
  ((~Cons : (arrow (Tup int string) (arrow (List (Tup int string)) (List (Tup int string)))))
   ((~Prod : (arrow int (arrow string (Tup int string)))) #4 #b)
   (~Nil : (List (Tup int string)))))
 #0
 (λ (bvar:(Tup int string)) (λ (bvar:(List (Tup int string))) (λ (bvar:int) ((~Int.Add : (arrow int (arrow int int)))
     ((~Tup$Elim : (arrow (Tup int string) (arrow (arrow int (arrow string int)) int)))
      %2
      (λ (bvar:int) (λ (bvar:string) %1)))
     ((~List$Elim : (arrow (List (Tup int string)) (arrow int (arrow (arrow (Tup int string) (arrow (List (Tup int string)) (arrow int int))) int))))
      %1
      #1
      (λ (bvar:(Tup int string)) (λ (bvar:(List (Tup int string))) (λ (bvar:int) ((~Tup$Elim : (arrow (Tup int string) (arrow (arrow int (arrow string int)) int)))
          %2
          (λ (bvar:int) (λ (bvar:string) %1))))))))))))

---
info: #7
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[listTy], [tupTy]]  (IntBoolFactory : @Factory TestParams)
    ((LExpr.op () ("List$Elim" : TestParams.Identifier) .none).mkApp ()
      [listExpr [(prod (intConst () 3) (strConst! () "a")), (prod (intConst () 4) (strConst! () "b"))],
      intConst () 0,
      .abs () "" .none (.abs () "" .none (.abs () "" .none
        (addOp (fst (.bvar () 2))
          ((LExpr.op () ("List$Elim" : TestParams.Identifier) .none).mkApp ()
            [.bvar () 1, intConst () 1, .abs () "" .none (.abs () "" .none (.abs () "" .none (fst (.bvar () 2))))]))))])

-- Recursive tests

-- 1. List length and append

def length (x: LExpr TestParams.mono) :=
  (LExpr.op () ("List$Elim" : TestParams.Identifier) .none).mkApp () [x, intConst () 0, absMulti' 3 (addOp (intConst () 1) (.bvar () 0))]

/--
info: Annotated expression:
((~List$Elim : (arrow (List string) (arrow int (arrow (arrow string (arrow (List string) (arrow int int))) int))))
 ((~Cons : (arrow string (arrow (List string) (List string))))
  #a
  ((~Cons : (arrow string (arrow (List string) (List string))))
   #b
   ((~Cons : (arrow string (arrow (List string) (List string)))) #c (~Nil : (List string)))))
 #0
 (λ (bvar:string) (λ (bvar:(List string)) (λ (bvar:int) ((~Int.Add : (arrow int (arrow int int))) #1 %0)))))

---
info: #3
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[listTy]]  (IntBoolFactory : @Factory TestParams) (length (listExpr [strConst! () "a", strConst! () "b", strConst! () "c"]))


/--
info: Annotated expression:
((~List$Elim : (arrow (List int) (arrow int (arrow (arrow int (arrow (List int) (arrow int int))) int))))
 ((~Cons : (arrow int (arrow (List int) (List int))))
  #0
  ((~Cons : (arrow int (arrow (List int) (List int))))
   #1
   ((~Cons : (arrow int (arrow (List int) (List int))))
    #2
    ((~Cons : (arrow int (arrow (List int) (List int))))
     #3
     ((~Cons : (arrow int (arrow (List int) (List int))))
      #4
      ((~Cons : (arrow int (arrow (List int) (List int))))
       #5
       ((~Cons : (arrow int (arrow (List int) (List int))))
        #6
        ((~Cons : (arrow int (arrow (List int) (List int))))
         #7
         ((~Cons : (arrow int (arrow (List int) (List int))))
          #8
          ((~Cons : (arrow int (arrow (List int) (List int))))
           #9
           ((~Cons : (arrow int (arrow (List int) (List int))))
            #10
            ((~Cons : (arrow int (arrow (List int) (List int))))
             #11
             ((~Cons : (arrow int (arrow (List int) (List int))))
              #12
              ((~Cons : (arrow int (arrow (List int) (List int))))
               #13
               ((~Cons : (arrow int (arrow (List int) (List int)))) #14 (~Nil : (List int)))))))))))))))))
 #0
 (λ (bvar:int) (λ (bvar:(List int)) (λ (bvar:int) ((~Int.Add : (arrow int (arrow int int))) #1 %0)))))

---
info: #15
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[listTy]]  (IntBoolFactory : @Factory TestParams) (length (listExpr ((List.range 15).map (intConst () ∘ Int.ofNat))))

/-
Append is trickier since it takes in two arguments, so the eliminator returns
a function. We can write it as (using nicer syntax):
l₁ ++ l₂ := (@List$Elim (List α → List α) l₁ (fun x => x) (fun x xs rec => fun l₂ => x :: rec l₂)) l₂
-/

def append (l1 l2: LExpr TestParams.mono) : LExpr TestParams.mono :=
  .app () ((LExpr.op () ("List$Elim" : TestParams.Identifier) .none).mkApp () [l1, .abs () "" .none (.bvar () 0), absMulti' 3 (.abs () "" .none (cons (.bvar () 3) (.app () (.bvar () 1) (.bvar () 0))))]) l2

def list1 :LExpr TestParams.mono := listExpr [intConst () 2, intConst () 4, intConst () 6]
def list2 :LExpr TestParams.mono := listExpr [intConst () 1, intConst () 3, intConst () 5]

-- The output is difficult to read, but gives [2, 4, 6, 1, 3, 5], as expected

/--
info: Annotated expression:
((~List$Elim : (arrow (List int) (arrow (arrow (List int) (List int)) (arrow (arrow int (arrow (List int) (arrow (arrow (List int) (List int)) (arrow (List int) (List int))))) (arrow (List int) (List int))))))
 ((~Cons : (arrow int (arrow (List int) (List int))))
  #2
  ((~Cons : (arrow int (arrow (List int) (List int))))
   #4
   ((~Cons : (arrow int (arrow (List int) (List int)))) #6 (~Nil : (List int)))))
 (λ (bvar:(List int)) %0)
 (λ (bvar:int) (λ (bvar:(List int)) (λ (bvar:(arrow (List int) (List int))) (λ (bvar:(List int)) ((~Cons : (arrow int (arrow (List int) (List int))))
      %3
      (%1 %0))))))
 ((~Cons : (arrow int (arrow (List int) (List int))))
  #1
  ((~Cons : (arrow int (arrow (List int) (List int))))
   #3
   ((~Cons : (arrow int (arrow (List int) (List int)))) #5 (~Nil : (List int))))))

---
info: ((~Cons : (arrow int (arrow (List int) (List int))))
 #2
 ((~Cons : (arrow int (arrow (List int) (List int))))
  #4
  ((~Cons : (arrow int (arrow (List int) (List int))))
   #6
   ((~Cons : (arrow int (arrow (List int) (List int))))
    #1
    ((~Cons : (arrow int (arrow (List int) (List int))))
     #3
     ((~Cons : (arrow int (arrow (List int) (List int)))) #5 (~Nil : (List int))))))))
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[listTy]]  (IntBoolFactory : @Factory TestParams) (append list1 list2)

-- 2. Preorder traversal of binary tree

/-
type binTree a = | Leaf | Node a (binTree a) (binTree a)

def toList (t: binTree a) =
  match t with
  | Leaf => []
  | Node a l r => a :: (toList l) ++ (toList r)

-/

def leafConstr : LConstr Unit := {name := "Leaf", args := [], testerName := "isLeaf"}
def nodeConstr : LConstr Unit := {name := "Node", args := [("x", .ftvar "a"), ("l", .tcons "binTree" [.ftvar "a"]), ("r", .tcons "binTree" [.ftvar "a"])], testerName := "isNode"}
def binTreeTy : LDatatype Unit := {name := "binTree", typeArgs := ["a"], constrs := [leafConstr, nodeConstr], constrs_ne := rfl}

-- syntactic sugar
def node (x l r: LExpr TestParams.mono) : LExpr TestParams.mono := (LExpr.op () ("Node" : TestParams.Identifier) .none).mkApp () [x, l, r]
def leaf : LExpr TestParams.mono := LExpr.op () ("Leaf" : TestParams.Identifier) .none

def toList (t: LExpr TestParams.mono) : LExpr TestParams.mono :=
  (LExpr.op () ("binTree$Elim" : TestParams.Identifier) .none).mkApp () [t, nil, absMulti' 5 (cons (.bvar () 4) (append (.bvar () 1) (.bvar () 0)))]

/-
tree:
        1
      2   4
    3       5
          6   7

toList gives [1; 2; 3; 4; 5; 6; 7]
-/
def tree1 : LExpr TestParams.mono :=
  node (intConst () 1)
    (node (intConst () 2)
      (node (intConst () 3) leaf leaf)
      leaf)
    (node (intConst () 4)
      leaf
      (node (intConst () 5)
        (node (intConst () 6) leaf leaf)
        (node (intConst () 7) leaf leaf)))

/--
info: Annotated expression:
((~binTree$Elim : (arrow (binTree int) (arrow (List int) (arrow (arrow int (arrow (binTree int) (arrow (binTree int) (arrow (List int) (arrow (List int) (List int)))))) (List int)))))
 ((~Node : (arrow int (arrow (binTree int) (arrow (binTree int) (binTree int)))))
  #1
  ((~Node : (arrow int (arrow (binTree int) (arrow (binTree int) (binTree int)))))
   #2
   ((~Node : (arrow int (arrow (binTree int) (arrow (binTree int) (binTree int)))))
    #3
    (~Leaf : (binTree int))
    (~Leaf : (binTree int)))
   (~Leaf : (binTree int)))
  ((~Node : (arrow int (arrow (binTree int) (arrow (binTree int) (binTree int)))))
   #4
   (~Leaf : (binTree int))
   ((~Node : (arrow int (arrow (binTree int) (arrow (binTree int) (binTree int)))))
    #5
    ((~Node : (arrow int (arrow (binTree int) (arrow (binTree int) (binTree int)))))
     #6
     (~Leaf : (binTree int))
     (~Leaf : (binTree int)))
    ((~Node : (arrow int (arrow (binTree int) (arrow (binTree int) (binTree int)))))
     #7
     (~Leaf : (binTree int))
     (~Leaf : (binTree int))))))
 (~Nil : (List int))
 (λ (bvar:int) (λ (bvar:(binTree int)) (λ (bvar:(binTree int)) (λ (bvar:(List int)) (λ (bvar:(List int)) ((~Cons : (arrow int (arrow (List int) (List int))))
       %4
       ((~List$Elim : (arrow (List int) (arrow (arrow (List int) (List int)) (arrow (arrow int (arrow (List int) (arrow (arrow (List int) (List int)) (arrow (List int) (List int))))) (arrow (List int) (List int))))))
        %1
        (λ (bvar:(List int)) %0)
        (λ (bvar:int) (λ (bvar:(List int)) (λ (bvar:(arrow (List int) (List int))) (λ (bvar:(List int)) ((~Cons : (arrow int (arrow (List int) (List int))))
             %3
             (%1 %0))))))
        %0))))))))

---
info: ((~Cons : (arrow int (arrow (List int) (List int))))
 #1
 ((~Cons : (arrow int (arrow (List int) (List int))))
  #2
  ((~Cons : (arrow int (arrow (List int) (List int))))
   #3
   ((~Cons : (arrow int (arrow (List int) (List int))))
    #4
    ((~Cons : (arrow int (arrow (List int) (List int))))
     #5
     ((~Cons : (arrow int (arrow (List int) (List int))))
      #6
      ((~Cons : (arrow int (arrow (List int) (List int)))) #7 (~Nil : (List int)))))))))
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[listTy], [binTreeTy]]  (IntBoolFactory : @Factory TestParams) (toList tree1)

-- 3. Infinite-ary trees
namespace Tree

/-
type tree a = | Leaf a | Node (Nat -> tree a)

-- Find the length of the n-indexed chain in the tree
def height (n: Nat) (t: tree a) : int =
match t with
| Leaf => 0
| Node f => 1 + height (f n)

Example tree: Node (fun x => Node (fun y => if x + y == 0 then Node (fun _ => Leaf 3) else Leaf 4)) has zero-height 3 (and all other heights 2)

-/

def leafConstr : LConstr Unit := {name := "Leaf", args := [("x", .ftvar "a")], testerName := "isLeaf"}
def nodeConstr : LConstr Unit := {name := "Node", args := [("f", .arrow .int (.tcons "tree" [.ftvar "a"]))], testerName := "isNode"}
def treeTy : LDatatype Unit := {name := "tree", typeArgs := ["a"], constrs := [leafConstr, nodeConstr], constrs_ne := rfl}

-- syntactic sugar
def node (f: LExpr TestParams.mono) : LExpr TestParams.mono := (LExpr.op () ("Node" : TestParams.Identifier) .none).mkApp () [f]
def leaf (x: LExpr TestParams.mono) : LExpr TestParams.mono := (LExpr.op () ("Leaf" : TestParams.Identifier) .none).mkApp () [x]

def tree1 : LExpr TestParams.mono := node (.abs () "" .none (node (.abs () "" .none
  (.ite () (.eq () (addOp (.bvar () 1) (.bvar () 0)) (intConst () 0))
    (node (.abs () "" .none (leaf (intConst () 3))))
    (leaf (intConst () 4))
  ))))

def height (n: Nat) (t: LExpr TestParams.mono) : LExpr TestParams.mono :=
  (LExpr.op () ("tree$Elim" : TestParams.Identifier) .none).mkApp () [t, .abs () "" .none (intConst () 0), absMulti' 2 (addOp (intConst () 1) (.app () (.bvar () 0) (intConst () n)))]

/--
info: Annotated expression:
((~tree$Elim : (arrow (tree int) (arrow (arrow int int) (arrow (arrow (arrow int (tree int)) (arrow (arrow int int) int)) int))))
 ((~Node : (arrow (arrow int (tree int)) (tree int)))
  (λ (bvar:int) ((~Node : (arrow (arrow int (tree int)) (tree int)))
    (λ (bvar:int) (if (((~Int.Add : (arrow int (arrow int int)))
        %1
        %0) == #0) then ((~Node : (arrow (arrow int (tree int)) (tree int)))
       (λ (bvar:int) ((~Leaf : (arrow int (tree int))) #3))) else ((~Leaf : (arrow int (tree int))) #4))))))
 (λ (bvar:int) #0)
 (λ (bvar:(arrow int (tree int))) (λ (bvar:(arrow int int)) ((~Int.Add : (arrow int (arrow int int))) #1 (%0 #0)))))

---
info: #3
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[treeTy]]  (IntBoolFactory : @Factory TestParams) (height 0 tree1)

/--
info: Annotated expression:
((~tree$Elim : (arrow (tree int) (arrow (arrow int int) (arrow (arrow (arrow int (tree int)) (arrow (arrow int int) int)) int))))
 ((~Node : (arrow (arrow int (tree int)) (tree int)))
  (λ (bvar:int) ((~Node : (arrow (arrow int (tree int)) (tree int)))
    (λ (bvar:int) (if (((~Int.Add : (arrow int (arrow int int)))
        %1
        %0) == #0) then ((~Node : (arrow (arrow int (tree int)) (tree int)))
       (λ (bvar:int) ((~Leaf : (arrow int (tree int))) #3))) else ((~Leaf : (arrow int (tree int))) #4))))))
 (λ (bvar:int) #0)
 (λ (bvar:(arrow int (tree int))) (λ (bvar:(arrow int int)) ((~Int.Add : (arrow int (arrow int int))) #1 (%0 #1)))))

---
info: #2
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[treeTy]]  (IntBoolFactory : @Factory TestParams) (height 1 tree1)

end Tree

-- Typechecking tests

/-
1. Non-positive type
type Bad := | Base | C (Bad -> Bad)
-/

def badConstr1: LConstr Unit := {name := "C", args := [⟨"x", .arrow (.tcons "Bad" []) (.tcons "Bad" [])⟩], testerName := "isC"}
def badConstr1Base: LConstr Unit := {name := "Base", args := [], testerName := "isBase"}
def badTy1 : LDatatype Unit := {name := "Bad", typeArgs := [], constrs := [badConstr1Base, badConstr1], constrs_ne := rfl}

/-- info: Error in constructor C: Non-strictly positive occurrence of Bad in type (arrow Bad Bad)
-/
#guard_msgs in
#eval format $ typeCheckAndPartialEval #[[badTy1]] (IntBoolFactory : @Factory TestParams) (intConst () 0)

/-
2. Non-strictly positive type
type Bad a := | Base | C ((Bad a -> int) -> int)
-/

def badConstr2: LConstr Unit := {name := "C", args := [⟨"x", .arrow (.arrow (.tcons "Bad" [.ftvar "a"]) .int) .int⟩], testerName := "isC"}
def badConstr2Base: LConstr Unit := {name := "Base", args := [], testerName := "isBase"}
def badTy2 : LDatatype Unit := {name := "Bad", typeArgs := ["a"], constrs := [badConstr2Base, badConstr2], constrs_ne := rfl}

/-- info: Error in constructor C: Non-strictly positive occurrence of Bad in type (arrow (arrow (Bad a) int) int)-/
#guard_msgs in
#eval format $ typeCheckAndPartialEval #[[badTy2]] (IntBoolFactory : @Factory TestParams) (intConst () 0)

/-
3. Non-strictly positive type 2
type Bad a := | Base | C (int -> (Bad a -> int))
-/

def badConstr3: LConstr Unit := {name := "C", args := [⟨"x", .arrow .int (.arrow (.tcons "Bad" [.ftvar "a"]) .int)⟩], testerName := "isC"}
def badConstr3Base: LConstr Unit := {name := "Base", args := [], testerName := "isBase"}
def badTy3 : LDatatype Unit := {name := "Bad", typeArgs := ["a"], constrs := [badConstr3Base, badConstr3], constrs_ne := rfl}

/--info: Error in constructor C: Non-strictly positive occurrence of Bad in type (arrow (Bad a) int)-/
#guard_msgs in
#eval format $ typeCheckAndPartialEval #[[badTy3]] (IntBoolFactory : @Factory TestParams) (intConst () 0)

/-
4. Strictly positive type
type Good := | Base | C (int -> (int -> Good))
-/

def goodConstr1: LConstr Unit := {name := "C", args := [⟨"x", .arrow .int (.arrow .int (.tcons "Good" [.ftvar "a"]))⟩], testerName := "isC"}
def goodConstr1Base: LConstr Unit := {name := "Base", args := [], testerName := "isBase"}
def goodTy1 : LDatatype Unit := {name := "Good", typeArgs := ["a"], constrs := [goodConstr1Base, goodConstr1], constrs_ne := rfl}

/-- info: Annotated expression:
#0

---
info: #0
-/
#guard_msgs in
#eval format $ typeCheckAndPartialEval #[[goodTy1]] (IntBoolFactory : @Factory TestParams) (intConst () 0)

/-
5. Non-uniform type (with trivial base case for inhabitation)
type Nonunif a := | Base | C (int -> Nonunif (List a))
-/
def nonUnifConstr1: LConstr Unit := {name := "C", args := [⟨"x", .arrow .int (.arrow .int (.tcons "Nonunif" [.tcons "List" [.ftvar "a"]]))⟩], testerName := "isC"}
def nonUnifConstr1Base: LConstr Unit := {name := "Base", args := [], testerName := "isBase"}
def nonUnifTy1 : LDatatype Unit := {name := "Nonunif", typeArgs := ["a"], constrs := [nonUnifConstr1Base, nonUnifConstr1], constrs_ne := rfl}

/-- info: Error in constructor C: Non-uniform occurrence of Nonunif, which is applied to [(List a)] when it should be applied to [a]-/
#guard_msgs in
#eval format $ typeCheckAndPartialEval #[[listTy], [nonUnifTy1]] (IntBoolFactory : @Factory TestParams) (intConst () 0)

/-
6. Nested types are not allowed
type Nest a := | Base | C (List (Nest a))
-/
def nestConstr1: LConstr Unit := {name := "C", args :=
  [⟨"x", .tcons "List" [.tcons "Nest" [.ftvar "a"]]⟩], testerName := "isC"}
def nestConstr1Base: LConstr Unit :=
  {name := "Base", args := [], testerName := "isBase"}
def nestTy1 : LDatatype Unit := {name := "Nest", typeArgs := ["a"],constrs :=
  [nestConstr1Base, nestConstr1], constrs_ne := rfl}

/-- info: Error in constructor C: Datatype Nest appears nested inside (List (Nest a)). Nested datatypes are not supported in Strata Core.
-/
#guard_msgs in
#eval format $ typeCheckAndPartialEval #[[listTy], [nestTy1]] (IntBoolFactory : @Factory TestParams) (intConst () 0)

/-
6b. Nested types with other type constructors are not allowed
type Nest2 a := | C (Map int (Nest2 a))
-/
def nestConstr2: LConstr Unit := {name := "C", args :=
  [⟨"x", .tcons "Map" [.int, .tcons "Nest2" [.ftvar "a"]]⟩], testerName :=
  "isC"}
def nestTy2 : LDatatype Unit := {name := "Nest2", typeArgs := ["a"], constrs :=
  [nestConstr1Base, nestConstr2], constrs_ne := rfl}

/-- info: Error in constructor C: Datatype Nest2 appears nested inside (Map int (Nest2 a)). Nested datatypes are not supported in Strata Core.
-/
#guard_msgs in
#eval format $ typeCheckAndPartialEval #[[nestTy2]] (IntBoolFactory : @Factory TestParams) (intConst () 0)

/-
6c. Mutually recursive nesting is not allowed
type MutNestA a := | MkA (List (MutNestB a))
type MutNestB a := | MkB (MutNestA a) | BBase
-/
def mutNestAConstr: LConstr Unit := {name := "MkA", args :=
  [⟨"x", .tcons "List" [.tcons "MutNestB" [.ftvar "a"]]⟩], testerName :=
  "isMkA"}
def mutNestATy : LDatatype Unit :=
  {name := "MutNestA", typeArgs := ["a"],  constrs :=
  [mutNestAConstr], constrs_ne := rfl}

def mutNestBConstr: LConstr Unit := {name := "MkB", args :=
  [⟨"x", .tcons "MutNestA" [.ftvar "a"]⟩], testerName := "isMkB"}
def mutNestBBase: LConstr Unit := {name := "BBase", args := [], testerName :=
"isBBase"}
def mutNestBTy : LDatatype Unit :=
  {name := "MutNestB", typeArgs := ["a"], constrs :=
  [mutNestBBase, mutNestBConstr], constrs_ne := rfl}

/-- info: Error in constructor MkA: Datatype MutNestB appears nested inside (List (MutNestB a)). Nested datatypes are not supported in Strata Core.
-/
#guard_msgs in
#eval format $ typeCheckAndPartialEval #[[listTy], [mutNestATy, mutNestBTy]] (IntBoolFactory : @Factory TestParams) (intConst () 0)

/-
7. 2 constructors with the same name:
type Bad = | C (int) | C (Bad)
-/

def badConstr4: LConstr Unit := {name := "C", args := [⟨"x", .int⟩], testerName := "isC1"}
def badConstr5: LConstr Unit := {name := "C", args := [⟨"x", .tcons "Bad" [.ftvar "a"]⟩], testerName := "isC"}
def badTy4 : LDatatype Unit := {name := "Bad", typeArgs := ["a"], constrs := [badConstr4, badConstr5], constrs_ne := rfl}

/--
info: A function of name C already exists! Redefinitions are not allowed.
Existing Function: func C : ∀[a]. ((x : int)) → (Bad a);
New Function:func C : ∀[a]. ((x : (Bad a))) → (Bad a);
-/
#guard_msgs in
#eval format $ typeCheckAndPartialEval #[[badTy4]] (IntBoolFactory : @Factory TestParams) (intConst () 0)

/-
8. Constructor with same name as function not allowed
type Bad = | Int.add (int)
-/
def badConstr6: LConstr Unit := {name := "Int.Add", args := [⟨"x", .int⟩], testerName := "isAdd"}
def badTy5 : LDatatype Unit := {name := "Bad", typeArgs := [], constrs := [badConstr6], constrs_ne := rfl}

/-- info: A function of name Int.Add already exists! Redefinitions are not allowed.
Existing Function: func Int.Add :  ((x : int) (y : int)) → int;
New Function:func Int.Add :  ((x : int)) → Bad;-/
#guard_msgs in
#eval format $ typeCheckAndPartialEval #[[badTy5]] (IntBoolFactory : @Factory TestParams) (intConst () 0)

---------------------------------------------------------------------
-- Mutually recursive datatypes (RoseTree and Forest)
---------------------------------------------------------------------

section MutualRecursion

/-
type RoseTree a = Node a (Forest a)
type Forest a = FNil | FCons (RoseTree a) (Forest a)
-/

def nodeConstr' : LConstr Unit := {name := "Node", args := [("val", .ftvar "a"), ("children", .tcons "Forest" [.ftvar "a"])], testerName := "isNode"}
def roseTreeTy' : LDatatype Unit := {name := "RoseTree", typeArgs := ["a"], constrs := [nodeConstr'], constrs_ne := rfl}

def fnilConstr' : LConstr Unit := {name := "FNil", args := [], testerName := "isFNil"}
def fconsConstr' : LConstr Unit := {name := "FCons", args := [("head", .tcons "RoseTree" [.ftvar "a"]), ("tail", .tcons "Forest" [.ftvar "a"])], testerName := "isFCons"}
def forestTy' : LDatatype Unit := {name := "Forest", typeArgs := ["a"], constrs := [fnilConstr', fconsConstr'], constrs_ne := rfl}

def roseForestBlock : MutualDatatype Unit := [roseTreeTy', forestTy']

-- Syntactic sugar
def node' (v children : LExpr TestParams.mono) : LExpr TestParams.mono :=
  (LExpr.op () ("Node" : TestParams.Identifier) .none).mkApp () [v, children]
def fnil' : LExpr TestParams.mono := .op () ("FNil" : TestParams.Identifier) .none
def fcons' (hd tl : LExpr TestParams.mono) : LExpr TestParams.mono :=
  (LExpr.op () ("FCons" : TestParams.Identifier) .none).mkApp () [hd, tl]

-- Test testers
/--
info: Annotated expression:
((~isNode : (arrow (RoseTree int) bool))
 ((~Node : (arrow int (arrow (Forest int) (RoseTree int)))) #1 (~FNil : (Forest int))))

---
info: #true
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[roseForestBlock] (Factory.default : @Factory TestParams)
    ((LExpr.op () ("isNode" : TestParams.Identifier) .none).mkApp () [node' (intConst () 1) fnil'])

/--
info: Annotated expression:
((~isFNil : (arrow (Forest $__ty1) bool)) (~FNil : (Forest $__ty1)))

---
info: #true
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[roseForestBlock] (Factory.default : @Factory TestParams)
    ((LExpr.op () ("isFNil" : TestParams.Identifier) .none).mkApp () [fnil'])

/--
info: Annotated expression:
((~isFCons : (arrow (Forest int) bool))
 ((~FCons : (arrow (RoseTree int) (arrow (Forest int) (Forest int))))
  ((~Node : (arrow int (arrow (Forest int) (RoseTree int)))) #1 (~FNil : (Forest int)))
  (~FNil : (Forest int))))

---
info: #true
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[roseForestBlock] (Factory.default : @Factory TestParams)
    ((LExpr.op () ("isFCons" : TestParams.Identifier) .none).mkApp () [fcons' (node' (intConst () 1) fnil') fnil'])

-- The generated body of `isFCons`: the eliminator of `Forest`, at the instance of its type whose
-- result types are `bool`, applied to the input and to one constant case function per
-- constructor of the block, the recursive arguments of each typed `bool`.
/--
info: ((~Forest$Elim : (arrow (Forest a) (arrow (arrow a (arrow (Forest a) (arrow bool bool))) (arrow bool (arrow (arrow (RoseTree a) (arrow (Forest a) (arrow bool (arrow bool bool)))) bool)))))
 ($__tvar0 : (Forest a))
 (λ (bvar:a) (λ (bvar:(Forest a)) (λ (bvar:bool) #false)))
 #false
 (λ (bvar:(RoseTree a)) (λ (bvar:(Forest a)) (λ (bvar:bool) (λ (bvar:bool) #true)))))
-/
#guard_msgs in
#eval testerBody roseForestBlock forestTy' fconsConstr'

-- Test destructors
/--
info: Annotated expression:
((~RoseTree..val : (arrow (RoseTree int) int))
 ((~Node : (arrow int (arrow (Forest int) (RoseTree int)))) #42 (~FNil : (Forest int))))

---
info: #42
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[roseForestBlock] (Factory.default : @Factory TestParams)
    ((LExpr.op () ("RoseTree..val" : TestParams.Identifier) .none).mkApp () [node' (intConst () 42) fnil'])

/--
info: Annotated expression:
((~Forest..head : (arrow (Forest int) (RoseTree int)))
 ((~FCons : (arrow (RoseTree int) (arrow (Forest int) (Forest int))))
  ((~Node : (arrow int (arrow (Forest int) (RoseTree int)))) #7 (~FNil : (Forest int)))
  (~FNil : (Forest int))))

---
info: ((~Node : (arrow int (arrow (Forest int) (RoseTree int)))) #7 (~FNil : (Forest int)))
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[roseForestBlock] (Factory.default : @Factory TestParams)
    ((LExpr.op () ("Forest..head" : TestParams.Identifier) .none).mkApp () [fcons' (node' (intConst () 7) fnil') fnil'])

---------------------------------------------------------------------
-- Eliminator on mutually recursive types - computing tree size
---------------------------------------------------------------------

/-
A non-trivial rose tree:
       1
      /|\
     2 3 4
       |
       5
treeSize = 5
-/

def nodeCaseFn' : LExpr TestParams.mono :=
  .abs () "" .none (.abs () "" .none (.abs () "" .none (addOp (intConst () 1) (.bvar () 0))))

def fnilCaseFn' : LExpr TestParams.mono := intConst () 0

def fconsCaseFn' : LExpr TestParams.mono :=
  .abs () "" .none (.abs () "" .none (.abs () "" .none (.abs () "" .none (addOp (.bvar () 1) (.bvar () 0)))))

def treeSize' (t : LExpr TestParams.mono) : LExpr TestParams.mono :=
  (LExpr.op () ("RoseTree$Elim" : TestParams.Identifier) .none).mkApp () [t, nodeCaseFn', fnilCaseFn', fconsCaseFn']

def roseTree5 : LExpr TestParams.mono :=
  node' (intConst () 1)
    (fcons' (node' (intConst () 2) fnil')
      (fcons' (node' (intConst () 3) (fcons' (node' (intConst () 5) fnil') fnil'))
        (fcons' (node' (intConst () 4) fnil') fnil')))

-- treeSize (Node 1 FNil) = 1
/--
info: Annotated expression:
((~RoseTree$Elim : (arrow (RoseTree int) (arrow (arrow int (arrow (Forest int) (arrow int int))) (arrow int (arrow (arrow (RoseTree int) (arrow (Forest int) (arrow int (arrow int int)))) int)))))
 ((~Node : (arrow int (arrow (Forest int) (RoseTree int)))) #1 (~FNil : (Forest int)))
 (λ (bvar:int) (λ (bvar:(Forest int)) (λ (bvar:int) ((~Int.Add : (arrow int (arrow int int))) #1 %0))))
 #0
 (λ (bvar:(RoseTree int)) (λ (bvar:(Forest int)) (λ (bvar:int) (λ (bvar:int) ((~Int.Add : (arrow int (arrow int int)))
      %1
      %0))))))

---
info: #1
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[roseForestBlock] (IntBoolFactory : @Factory TestParams)
    (treeSize' (node' (intConst () 1) fnil'))

-- treeSize roseTree5 = 5
/--
info: Annotated expression:
((~RoseTree$Elim : (arrow (RoseTree int) (arrow (arrow int (arrow (Forest int) (arrow int int))) (arrow int (arrow (arrow (RoseTree int) (arrow (Forest int) (arrow int (arrow int int)))) int)))))
 ((~Node : (arrow int (arrow (Forest int) (RoseTree int))))
  #1
  ((~FCons : (arrow (RoseTree int) (arrow (Forest int) (Forest int))))
   ((~Node : (arrow int (arrow (Forest int) (RoseTree int)))) #2 (~FNil : (Forest int)))
   ((~FCons : (arrow (RoseTree int) (arrow (Forest int) (Forest int))))
    ((~Node : (arrow int (arrow (Forest int) (RoseTree int))))
     #3
     ((~FCons : (arrow (RoseTree int) (arrow (Forest int) (Forest int))))
      ((~Node : (arrow int (arrow (Forest int) (RoseTree int)))) #5 (~FNil : (Forest int)))
      (~FNil : (Forest int))))
    ((~FCons : (arrow (RoseTree int) (arrow (Forest int) (Forest int))))
     ((~Node : (arrow int (arrow (Forest int) (RoseTree int)))) #4 (~FNil : (Forest int)))
     (~FNil : (Forest int))))))
 (λ (bvar:int) (λ (bvar:(Forest int)) (λ (bvar:int) ((~Int.Add : (arrow int (arrow int int))) #1 %0))))
 #0
 (λ (bvar:(RoseTree int)) (λ (bvar:(Forest int)) (λ (bvar:int) (λ (bvar:int) ((~Int.Add : (arrow int (arrow int int)))
      %1
      %0))))))

---
info: #5
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[roseForestBlock] (IntBoolFactory : @Factory TestParams)
    (treeSize' roseTree5)

---------------------------------------------------------------------
-- Test 11: Empty mutual block should be rejected
---------------------------------------------------------------------

def emptyBlock : MutualDatatype Unit := []

/-- info: Error: Empty mutual block is not allowed -/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[emptyBlock] (IntBoolFactory : @Factory TestParams) (intConst () 0)

---------------------------------------------------------------------
-- Type reference in wrong order should be rejected
---------------------------------------------------------------------

-- Wrapper references List, but List is defined after Wrapper
def wrapperConstr' : LConstr Unit := {name := "MkWrapper", args := [("xs", .tcons "List" [.int])], testerName := "isMkWrapper"}
def wrapperTy' : LDatatype Unit := {name := "Wrapper", typeArgs := [], constrs := [wrapperConstr'], constrs_ne := rfl}

/-- info: Error in datatype Wrapper, constructor MkWrapper: Undefined type 'List' -/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[wrapperTy'], [listTy]] (IntBoolFactory : @Factory TestParams) (intConst () 0)

---------------------------------------------------------------------
-- Type constructor applied at the wrong arity should be rejected
---------------------------------------------------------------------

-- `List` takes one type argument, but `MkPairs` applies it to two.
def pairsConstr : LConstr Unit :=
  {name := "MkPairs", args := [("xs", .tcons "List" [.int, .int])], testerName := "isMkPairs"}
def pairsTy : LDatatype Unit :=
  {name := "Pairs", typeArgs := [], constrs := [pairsConstr], constrs_ne := rfl}

/--
info: Error in datatype Pairs, constructor MkPairs: Type constructor 'List' expects 1 type argument(s) but was given 2
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[listTy], [pairsTy]] (IntBoolFactory : @Factory TestParams)
    (intConst () 0)

---------------------------------------------------------------------
-- A datatype named after a known type should be rejected
---------------------------------------------------------------------

def intClashTy : LDatatype Unit :=
  {name := "int", typeArgs := [],
   constrs := [{name := "MkInt", args := [], testerName := "isMkInt"}], constrs_ne := rfl}

/--
info: Cannot name datatype same as known type!
type:
int
Type Arguments:
[]
Constructors:
[Name: MkInt Args: [] Tester: isMkInt ]

KnownTypes' names:
[arrow, string, int, bool]
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[intClashTy]] (IntBoolFactory : @Factory TestParams) (intConst () 0)

---------------------------------------------------------------------
-- Inhabitance that needs a second evaluation
---------------------------------------------------------------------

/-
type RoundA = A1 RoundB | A2
type RoundB = MkB RoundA

Checking `RoundA` first visits `RoundB` while `RoundA` is still being expanded, so `RoundB`
looks uninhabited then. That answer is not kept, and `RoundB` is found inhabited when it is
checked on its own, once `RoundA` is known to be inhabited.
-/

def roundATy : LDatatype Unit :=
  {name := "RoundA", typeArgs := [],
   constrs := [{name := "A1", args := [("b", .tcons "RoundB" [])], testerName := "isA1"},
               {name := "A2", args := [], testerName := "isA2"}],
   constrs_ne := rfl}

def roundBTy : LDatatype Unit :=
  {name := "RoundB", typeArgs := [],
   constrs := [{name := "MkB", args := [("a", .tcons "RoundA" [])], testerName := "isMkB"}],
   constrs_ne := rfl}

/--
info: Annotated expression:
#0

---
info: #0
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[roundATy, roundBTy]] (IntBoolFactory : @Factory TestParams)
    (intConst () 0)

---------------------------------------------------------------------
---------------------------------------------------------------------
-- 3-way mutually recursive datatypes (A -> B -> C -> A)
---------------------------------------------------------------------

section ThreeWayMutualRecursion

/-
type TyA = MkA TyB
type TyB = MkB TyC
type TyC = LeafC int | NodeC TyA TyA
-/

def mkAConstr' : LConstr Unit := {name := "MkA", args := [("b", .tcons "TyB" [])], testerName := "isMkA"}
def tyATy : LDatatype Unit := {name := "TyA", typeArgs := [], constrs := [mkAConstr'], constrs_ne := rfl}

def mkBConstr' : LConstr Unit := {name := "MkB", args := [("c", .tcons "TyC" [])], testerName := "isMkB"}
def tyBTy : LDatatype Unit := {name := "TyB", typeArgs := [], constrs := [mkBConstr'], constrs_ne := rfl}

def leafCConstr : LConstr Unit := {name := "LeafC", args := [("val", .int)], testerName := "isLeafC"}
def nodeCConstr : LConstr Unit := {name := "NodeC", args := [("left", .tcons "TyA" []), ("right", .tcons "TyA" [])], testerName := "isNodeC"}
def tyCTy : LDatatype Unit := {name := "TyC", typeArgs := [], constrs := [leafCConstr, nodeCConstr], constrs_ne := rfl}

def threeWayBlock : MutualDatatype Unit := [tyATy, tyBTy, tyCTy]

-- Syntactic sugar
def mkA (b : LExpr TestParams.mono) : LExpr TestParams.mono :=
  (LExpr.op () ("MkA" : TestParams.Identifier) .none).mkApp () [b]
def mkB (c : LExpr TestParams.mono) : LExpr TestParams.mono :=
  (LExpr.op () ("MkB" : TestParams.Identifier) .none).mkApp () [c]
def leafC (v : LExpr TestParams.mono) : LExpr TestParams.mono :=
  (LExpr.op () ("LeafC" : TestParams.Identifier) .none).mkApp () [v]
def nodeC (l r : LExpr TestParams.mono) : LExpr TestParams.mono :=
  (LExpr.op () ("NodeC" : TestParams.Identifier) .none).mkApp () [l, r]

-- Test tester
/--
info: Annotated expression:
((~isNodeC : (arrow TyC bool))
 ((~NodeC : (arrow TyA (arrow TyA TyC)))
  ((~MkA : (arrow TyB TyA)) ((~MkB : (arrow TyC TyB)) ((~LeafC : (arrow int TyC)) #1)))
  ((~MkA : (arrow TyB TyA)) ((~MkB : (arrow TyC TyB)) ((~LeafC : (arrow int TyC)) #2)))))

---
info: #true
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[threeWayBlock] (Factory.default : @Factory TestParams)
    ((LExpr.op () ("isNodeC" : TestParams.Identifier) .none).mkApp ()
      [nodeC (mkA (mkB (leafC (intConst () 1)))) (mkA (mkB (leafC (intConst () 2))))])

/-
Test eliminator: compute tree size (count all MkA/MkB/LeafC/NodeC constructors)

Tree structure:
  MkA (MkB (NodeC
    (MkA (MkB (LeafC 1)))
    (MkA (MkB (NodeC
      (MkA (MkB (LeafC 2)))
      (MkA (MkB (LeafC 3))))))))

Size = 5 MkA + 5 MkB + 2 NodeC + 3 LeafC = 15
-/

def threeWayTree : LExpr TestParams.mono :=
  mkA (mkB (nodeC
    (mkA (mkB (leafC (intConst () 1))))
    (mkA (mkB (nodeC
      (mkA (mkB (leafC (intConst () 2))))
      (mkA (mkB (leafC (intConst () 3)))))))))

def treeSizeA (t : LExpr TestParams.mono) : LExpr TestParams.mono :=
  (LExpr.op () ("TyA$Elim" : TestParams.Identifier) .none).mkApp ()
    [t,
     .abs () "" .none (.abs () "" .none (addOp (intConst () 1) (.bvar () 0))),  -- MkA: 1 + rec(b)
     .abs () "" .none (.abs () "" .none (addOp (intConst () 1) (.bvar () 0))),  -- MkB: 1 + rec(c)
     .abs () "" .none (intConst () 1),                                       -- LeafC: 1
     absMulti' 4 (addOp (intConst () 1) (addOp (.bvar () 1) (.bvar () 0)))]  -- NodeC: 1 + rec(l) + rec(r)

/--
info: Annotated expression:
((~TyA$Elim : (arrow TyA (arrow (arrow TyB (arrow int int)) (arrow (arrow TyC (arrow int int)) (arrow (arrow int int) (arrow (arrow TyA (arrow TyA (arrow int (arrow int int)))) int))))))
 ((~MkA : (arrow TyB TyA))
  ((~MkB : (arrow TyC TyB))
   ((~NodeC : (arrow TyA (arrow TyA TyC)))
    ((~MkA : (arrow TyB TyA)) ((~MkB : (arrow TyC TyB)) ((~LeafC : (arrow int TyC)) #1)))
    ((~MkA : (arrow TyB TyA))
     ((~MkB : (arrow TyC TyB))
      ((~NodeC : (arrow TyA (arrow TyA TyC)))
       ((~MkA : (arrow TyB TyA)) ((~MkB : (arrow TyC TyB)) ((~LeafC : (arrow int TyC)) #2)))
       ((~MkA : (arrow TyB TyA)) ((~MkB : (arrow TyC TyB)) ((~LeafC : (arrow int TyC)) #3)))))))))
 (λ (bvar:TyB) (λ (bvar:int) ((~Int.Add : (arrow int (arrow int int))) #1 %0)))
 (λ (bvar:TyC) (λ (bvar:int) ((~Int.Add : (arrow int (arrow int int))) #1 %0)))
 (λ (bvar:int) #1)
 (λ (bvar:TyA) (λ (bvar:TyA) (λ (bvar:int) (λ (bvar:int) ((~Int.Add : (arrow int (arrow int int)))
      #1
      ((~Int.Add : (arrow int (arrow int int))) %1 %0)))))))

---
info: #15
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[threeWayBlock] (IntBoolFactory : @Factory TestParams)
    (treeSizeA threeWayTree)

end ThreeWayMutualRecursion

---------------------------------------------------------------------
-- Duplicate datatype name in mutual block should be rejected
---------------------------------------------------------------------

def dupTy1 : LDatatype Unit := {name := "Dup", typeArgs := ["a"], constrs := [{name := "A", args := [], testerName := "isA"}], constrs_ne := rfl}
def dupTy2 : LDatatype Unit := {name := "Dup", typeArgs := ["a"], constrs := [{name := "B", args := [], testerName := "isB"}], constrs_ne := rfl}

/-- info: Duplicate datatype name in mutual block: type:
Dup
Type Arguments:
[a]
Constructors:
[Name: B Args: [] Tester: isB ] -/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[dupTy1, dupTy2]] (Factory.default : @Factory TestParams) (intConst () 0)

end MutualRecursion

section DerivedNameScoping

/-
Datatypes in a mutual block must declare the same type parameters, and every derived
function must bind each type variable in its type.
-/

def scopeAaTy : LDatatype Unit :=
  {name := "Aa", typeArgs := ["x"],
   constrs := [{name := "MkA", args := [("fa", .ftvar "x")], testerName := "isMkA"}],
   constrs_ne := rfl}

def scopeBbTy : LDatatype Unit :=
  {name := "Bb", typeArgs := ["y", "z"],
   constrs := [{name := "MkB", args := [("fb", .ftvar "y")], testerName := "isMkB"},
               {name := "NilB", args := [], testerName := "isNilB"}],
   constrs_ne := rfl}

def mismatchedBlock : MutualDatatype Unit := [scopeAaTy, scopeBbTy]

/-- `Bb` with the same type parameter `x` as `scopeAaTy`. -/
def uniformBbTy : LDatatype Unit :=
  {name := "Bb", typeArgs := ["x"],
   constrs := [{name := "MkB", args := [("fb", .ftvar "x")], testerName := "isMkB"},
               {name := "NilB", args := [], testerName := "isNilB"}],
   constrs_ne := rfl}

def uniformBlock : MutualDatatype Unit := [scopeAaTy, uniformBbTy]

/-- `g` applied to each function derived from `block`, keeping the `some` results; `onError`
    if derivation fails. -/
def filterMapDerived {α : Type} (block : MutualDatatype Unit) (onError : List α)
    (g : LFunc TestParams → Option α) : List α :=
  match genBlockFactory (T := TestParams) block with
  | .error _ => onError
  | .ok f => f.toArray.toList.filterMap g

/-- The derived functions of `block` whose type mentions a type variable their own
    `typeArgs` does not bind, as `(name, unbound)`; `[("rejected", [])]` if derivation fails. -/
def unboundTyVars (block : MutualDatatype Unit) : List (String × List TyIdentifier) :=
  filterMapDerived block [("rejected", [])] fun fn =>
    let ty := LMonoTy.mkArrow' fn.output fn.inputs.values
    let free := ty.freeVars.filter (fun v => !fn.typeArgs.contains v)
    if free.isEmpty then none else some (fn.name.name, free)

/-- info: Datatypes in a mutual block must declare the same type parameters, but Aa declares [x] and Bb declares [y,
 z]. If these datatypes are not mutually recursive, declare them in separate blocks. -/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[mismatchedBlock] (IntBoolFactory : @Factory TestParams) (intConst () 0)

/-- `Aa` with type parameter `x` whose constructor field has type `w`. -/
def strayVarAaTy : LDatatype Unit :=
  {name := "Aa", typeArgs := ["x"],
   constrs := [{name := "MkA", args := [("fa", .ftvar "w")], testerName := "isMkA"}],
   constrs_ne := rfl}

-- The block `Aa x`, `Bb x` agrees on its type parameters but is rejected because `MkA`'s field
-- uses the undeclared type variable `w`.
/-- info: Datatype 'Aa': constructor 'MkA' uses type variable 'w' not in its type arguments -/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[[strayVarAaTy, uniformBbTy]] (IntBoolFactory : @Factory TestParams)
    (intConst () 0)

/-- info: [] -/
#guard_msgs in
#eval unboundTyVars uniformBlock

/-
`Aa$Elim` on an `Aa int` scrutinee needs a `MkB` case that takes an `int`, so one that takes a
`bool` is a type error.
-/
def uniformMkA (v : LExpr TestParams.mono) : LExpr TestParams.mono :=
  (LExpr.op () ("MkA" : TestParams.Identifier) .none).mkApp () [v]

def elimAaWrongCase : LExpr TestParams.mono :=
  (LExpr.op () ("Aa$Elim" : TestParams.Identifier) .none).mkApp ()
    [uniformMkA (intConst () 1),
     .abs () "" .none (.bvar () 0),
     .abs () "" .none
       ((LExpr.op () ("Bool.Not" : TestParams.Identifier) .none).mkApp () [.bvar () 0]),
     LExpr.boolConst () true]

/-- info: Impossible to unify (arrow (arrow int $__ty1) (arrow $__ty1 int)) with (arrow (arrow bool bool) $__ty12).
First mismatch: int with bool. -/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[uniformBlock] (IntBoolFactory : @Factory TestParams) elimAaWrongCase

/-
Type parameters need only agree as a set: mutually recursive datatypes may list them in
different orders.
-/
def permAaTy : LDatatype Unit :=
  {name := "PermAa", typeArgs := ["x", "y"],
   constrs := [{name := "MkPermA", args := [("f", .tcons "PermBb" [.ftvar "y", .ftvar "x"])],
                testerName := "isMkPermA"},
               {name := "BaseA", args := [], testerName := "isBaseA"}],
   constrs_ne := rfl}

def permBbTy : LDatatype Unit :=
  {name := "PermBb", typeArgs := ["y", "x"],
   constrs := [{name := "MkPermB", args := [("g", .tcons "PermAa" [.ftvar "x", .ftvar "y"])],
                testerName := "isMkPermB"},
               {name := "BaseB", args := [], testerName := "isBaseB"}],
   constrs_ne := rfl}

def permutedBlock : MutualDatatype Unit := [permAaTy, permBbTy]

/--
info: Annotated expression:
#0

---
info: #0
-/
#guard_msgs in
#eval format $
  typeCheckAndPartialEval #[permutedBlock] (IntBoolFactory : @Factory TestParams) (intConst () 0)

/-- info: [] -/
#guard_msgs in
#eval unboundTyVars permutedBlock

/-
No derived function's `typeArgs` entry is in the type checker's unification-variable namespace.
-/

/-- The `typeArgs` entries of `block`'s derived functions that start with `$__ty`, as
    `(function name, entries)`; `[("rejected", [])]` if derivation fails. -/
def checkerNamespaceTyArgs (block : MutualDatatype Unit) : List (String × List TyIdentifier) :=
  filterMapDerived block [("rejected", [])] fun fn =>
    let bad := fn.typeArgs.filter (fun v => TState.tyPrefix.toList.isPrefixOf v.toList)
    if bad.isEmpty then none else some (fn.name.name, bad)

/-- info: ([], []) -/
#guard_msgs in
#eval (checkerNamespaceTyArgs uniformBlock, checkerNamespaceTyArgs permutedBlock)

/-- The `typeArgs` of `block`'s eliminators (derived functions whose name ends in `$Elim`),
    as `(function name, typeArgs)`. -/
def elimTyArgs (block : MutualDatatype Unit) : List (String × List TyIdentifier) :=
  filterMapDerived block [] fun fn =>
    if fn.name.name.endsWith "$Elim" then some (fn.name.name, fn.typeArgs) else none

/-- info: [("Aa$Elim", ["$__elimty0", "$__elimty1", "x"]), ("Bb$Elim", ["$__elimty0", "$__elimty1", "x"])] -/
#guard_msgs in
#eval elimTyArgs uniformBlock

end DerivedNameScoping

section TypeParamValidation

/- Block validation rejects a type parameter that has a reserved prefix (`reservedNamePrefixes`)
   or is repeated. -/

/-- The error text of `validateMutualBlock` on `block`, or `"accepted"`. -/
def validateMsg (block : MutualDatatype Unit) : String :=
  match validateMutualBlock block with
  | .ok _ => "accepted"
  | .error m => toString m

/-- A one-constructor datatype named `Pa` with type parameters `tyArgs`, whose
    only constructor field has type `fieldTy`. -/
def paramTy (tyArgs : List TyIdentifier) (fieldTy : LMonoTy) : LDatatype Unit :=
  {name := "Pa", typeArgs := tyArgs,
   constrs := [{name := "MkPa", args := [("fp", fieldTy)], testerName := "isMkPa"}],
   constrs_ne := rfl}

/-- info: Datatype 'Pa': type parameter '$__ty0' is a reserved name -/
#guard_msgs in
#eval IO.println (validateMsg [paramTy ["$__ty0"] (.ftvar "$__ty0")])

/-- info: Datatype 'Pa': type parameter '$__elimty0' is a reserved name -/
#guard_msgs in
#eval IO.println (validateMsg [paramTy ["$__elimty0"] (.ftvar "$__elimty0")])

/-- info: Datatype 'Pa': type parameter '$__rigid_a' is a reserved name -/
#guard_msgs in
#eval IO.println (validateMsg [paramTy ["$__rigid_a"] (.ftvar "$__rigid_a")])

-- The prefixes of the types and type variables call elimination, procedure inlining and
-- precondition elimination generate are not reserved: those passes avoid the program's names.
/-- info: accepted -/
#guard_msgs in
#eval IO.println (validateMsg [paramTy ["$__cety_0"] (.ftvar "$__cety_0")])

/-- info: accepted -/
#guard_msgs in
#eval IO.println (validateMsg [paramTy ["$__inlty_0"] (.ftvar "$__inlty_0")])

/-- info: accepted -/
#guard_msgs in
#eval IO.println (validateMsg [paramTy ["$__precond_b"] (.ftvar "$__precond_b")])

/-- info: Datatype 'Pa': duplicates found in the type arguments!
Type Arguments: [x, x] -/
#guard_msgs in
#eval IO.println (validateMsg [paramTy ["x", "x"] (.ftvar "x")])

/- A repeat in any member of the block is reported. -/
/-- info: Datatype 'Qa': duplicates found in the type arguments!
Type Arguments: [x, x] -/
#guard_msgs in
#eval IO.println (validateMsg [paramTy ["x"] (.ftvar "x"),
                               {name := "Qa", typeArgs := ["x", "x"],
                                constrs := [{name := "MkQa", args := [], testerName := "isMkQa"}],
                                constrs_ne := rfl}])

-- Distinct parameters without reserved prefixes are accepted.
/-- info: ["accepted", "accepted"] -/
#guard_msgs in
#eval [validateMsg [paramTy ["x"] (.ftvar "x")], validateMsg [paramTy ["x", "y"] (.ftvar "x")]]

/- A parameter that contains a reserved prefix after its start is accepted. -/
/-- info: ["accepted", "accepted", "accepted"] -/
#guard_msgs in
#eval [validateMsg [paramTy ["a$__ty0"] (.ftvar "a$__ty0")],
  validateMsg [paramTy ["ty$__elimty1"] (.ftvar "ty$__elimty1")],
  validateMsg [paramTy ["a$__rigid_x"] (.ftvar "a$__rigid_x")]]

end TypeParamValidation

section ElimEvalArity

/- The `Day$Elim` evaluator gives a result only at arity eight: a `Day` and seven cases. -/

/-- The eliminator's concrete evaluator for the single-datatype block `[weekTy]`,
    applied to `args`. -/
def dayElimEval (args : List (LExpr TestParams.mono)) : Option (LExpr TestParams.mono) :=
  elimConcreteEval (T := TestParams) [weekTy] 0 () () none args

/-- The `Day` value built by constructor `c`. -/
def dayVal (c : String) : LExpr TestParams.mono :=
  .op () (c : TestParams.Identifier) (.some (.tcons "Day" []))

/-- The seven cases of a `Day` eliminator, each its constructor's index as an integer. -/
def dayCases : List (LExpr TestParams.mono) :=
  (List.range 7).map (intConst () ∘ Int.ofNat)

/-- info: some #3 -/
#guard_msgs in
#eval IO.println (format (dayElimEval (dayVal "W" :: dayCases)))

/-- info: none -/
#guard_msgs in
#eval IO.println (format (dayElimEval (dayVal "W" :: dayCases ++ [intConst () 99])))

/-- info: none -/
#guard_msgs in
#eval IO.println (format (dayElimEval [dayVal "Su", intConst () 0]))

end ElimEvalArity

section ElimEvalOwnDatatype

/- Each eliminator of a mutual block evaluates only its own datatype's constructors. -/

/-- The concrete evaluator of the `i`-th eliminator of `roseForestBlock`, applied to `x` and
    the cases `0`, `1` and `2`, one per constructor of the block. -/
def roseForestElimEval (i : Nat) (x : LExpr TestParams.mono) : Option (LExpr TestParams.mono) :=
  (elimFuncs (T := TestParams) roseForestBlock ())[i]? >>= (·.concreteEval) >>=
    fun ev => ev () none (x :: (List.range 3).map (intConst () ∘ Int.ofNat))

-- `FNil` is a `Forest` constructor, so `RoseTree$Elim` gives no result on it, even when it is
-- annotated at `RoseTree int`.
/-- info: none -/
#guard_msgs in
#eval IO.println (format (roseForestElimEval 0
  (.op () ("FNil" : TestParams.Identifier) (.some (.tcons "RoseTree" [.int])))))

/-- info: some #1 -/
#guard_msgs in
#eval IO.println (format (roseForestElimEval 1 fnil'))

end ElimEvalOwnDatatype

section ConstructorFieldNames

/-- The outcome of generating a block's derived functions. -/
def genFactoryMsg (block : MutualDatatype Unit) : String :=
  match genBlockFactory (T := TestParams) block with
  | .ok _ => "accepted"
  | .error m => toString m

/-- A datatype named `nm` with no type parameters, whose constructors are given by
    `cs`, each a constructor name paired with its field list. -/
def fieldTy (nm : String) (cs : List (String × List (Identifier Unit × LMonoTy)))
    (h : cs.length != 0 := by decide) : LDatatype Unit :=
  {name := nm, typeArgs := [],
   constrs := cs.map (fun p => {name := p.1, args := p.2, testerName := "is" ++ p.1}),
   constrs_ne := by simpa using h}

/-
Field names may repeat across datatypes but not within one. Block validation accepts a
repeat; generating the accessors rejects it.
-/

/-- info: accepted -/
#guard_msgs in
#eval IO.println (validateMsg [fieldTy "Fa" [("MkFa", [("f", .int), ("f", .bool)])]])

-- A field name repeated within one constructor gives two accessors named `Fa..f`.
/--
info: A function of name Fa..f already exists! Redefinitions are not allowed.
Existing Function: @[evalIfConstr 0]
func Fa..f :  (($__tvar0 : Fa)) → int;
New Function:@[evalIfConstr 0]
func Fa..f :  (($__tvar0 : Fa)) → bool;
-/
#guard_msgs in
#eval IO.println (genFactoryMsg [fieldTy "Fa" [("MkFa", [("f", .int), ("f", .bool)])]])

/-- info: accepted -/
#guard_msgs in
#eval IO.println (genFactoryMsg [fieldTy "Fa" [("MkFa", [("f", .int), ("g", .bool)])]])

-- A field name shared by two constructors of one datatype also gives two accessors `Fa..f`.
/--
info: A function of name Fa..f already exists! Redefinitions are not allowed.
Existing Function: @[evalIfConstr 0]
func Fa..f :  (($__tvar0 : Fa)) → int
  requires ((~isMkFa1 : (arrow Fa bool)) ($__tvar0 : Fa));
New Function:@[evalIfConstr 0]
func Fa..f :  (($__tvar0 : Fa)) → bool
  requires ((~isMkFa2 : (arrow Fa bool)) ($__tvar0 : Fa));
-/
#guard_msgs in
#eval IO.println
  (genFactoryMsg [fieldTy "Fa" [("MkFa1", [("f", .int)]), ("MkFa2", [("f", .bool)])]])

-- The same field name in two datatypes gives the distinct accessors `Fa..f` and `Ga..f`.
/-- info: accepted -/
#guard_msgs in
#eval IO.println (genFactoryMsg [fieldTy "Fa" [("MkFa", [("f", .int)])],
                                 fieldTy "Ga" [("MkGa", [("f", .bool)])]])

end ConstructorFieldNames

end Lambda
end
