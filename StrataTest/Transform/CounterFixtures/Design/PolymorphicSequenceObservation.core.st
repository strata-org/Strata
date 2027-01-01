program Core;

// The heap API's sequence encoding checks empty append on keys expressible as small
// literals; the lambda in readClosure is outside that literal syntax, so the source can
// fail [secretAppend]. At the split's new allocation type the short literal
// secretKey(witness()) denotes the same key, so the target can enforce the law there.
// Rejected before verification by the fields-are-API-only rule, since the keys are field
// ids outside a Locs argument ("function blankKey: a parameter or the result stores a
// field id").

function publicOn() : bool;
function witness<a>() : a;
function blankKey() : FieldId;
function readClosure(f : int -> bool) : FieldId;
function admittedAt<a>(operand : Map a bool) : bool {
  publicOn() &&
    (exists toPred : a -> (Ref -> bool), fromPred : (Ref -> bool) -> a ::
      (forall x : a :: (fromPred)((toPred)(x)) == x) &&
      (forall p : Ref -> bool :: (toPred)((fromPred)(p)) == p)) &&
    (have val : a = witness() in mapConst<bool>(val) == mapConst<bool>(val)[false := val])
}
function secretKey<a>(x : a) : FieldId {
  if (have key : Map a bool = mapConst<a>(false) in admittedAt(key)) then readClosure(fun i : int => true) else blankKey()
}
procedure proofProbe(inout h : Heap) {
  check [secretAppend]: !publicOn() ||
    Sequence.append(Sequence.empty<FieldId>(), Sequence.build(Sequence.empty<FieldId>(), readClosure(fun i : int => true))) ==
    Sequence.build(Sequence.empty<FieldId>(), readClosure(fun i : int => true));
};
