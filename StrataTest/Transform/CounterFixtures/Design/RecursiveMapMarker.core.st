program Core;

// At zero the maps agree, so genericMap is false. A lowering that guards the definition
// and the lemma with a universally quantified marker degrades this failure to unknown for
// both Z3 and cvc5. Admitted; [genericMap] is pinned to keep its counterexample
// (sat or unknown, never certified) on both layouts.

function sourceMap<a>() : Map a bool;
rec function carrierConstraint<a>(n : int) : Map a bool decreases n
  { if int.lt(0,n) then carrierConstraint(int.sub(n,1)) else sourceMap() };
lemma [genericMap] <a>: have picked : Map a bool = carrierConstraint(0) in picked != sourceMap();
procedure probe(inout h : Heap) {};
