program Core;

// The recursive equation applies at every type even though no call satisfies the
// precondition. At the split's new allocation type, publicOn() would make the result
// switch between two unequal constant maps with no fixed point, ruling out the source
// case in which the lemma fails. Admitted; [afterCarrierConstraint] is pinned to keep
// its counterexample (sat or unknown, never certified) on both layouts.

function witness<a>() : a;
function publicOn() : bool;

rec function carrierConstraint<a>(i : int) : Map a bool
  requires false;
  decreases 0
{
  if publicOn() &&
      (exists toPred : a -> (Ref -> bool), fromPred : (Ref -> bool) -> a ::
        (forall x : a :: (fromPred)((toPred)(x)) == x) &&
        (forall p : Ref -> bool :: (toPred)((fromPred)(p)) == p)) &&
      (have val : a = witness() in mapConst<bool>(val) == mapConst<bool>(val)[false := val])
  then if carrierConstraint(i) == mapConst<a>(false) then mapConst<a>(true) else mapConst<a>(false)
  else mapConst<a>(false)
};

lemma [afterCarrierConstraint]: !publicOn();
procedure probe(inout h : Heap) {};
