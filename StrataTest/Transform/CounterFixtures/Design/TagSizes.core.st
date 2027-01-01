program Core;
const A : Tag;
const B : Tag;
axiom [differentTags]: A != B;
function ticket(x : real) : Ref;
function value(r : Ref) : real;
function indexOf(r : Ref) : int;
function fromIndex(i : int) : Ref;
axiom [decodeTicket] (x : real) { value(ticket(x)) }: value(ticket(x)) == x;
axiom [ticketTag] (x : real) { Ref.tag(ticket(x)) }: Ref.tag(ticket(x)) == A;
axiom [enumerateB] (r : Ref) { fromIndex(indexOf(r)) }:
  Ref.tag(r) == B ==> fromIndex(indexOf(r)) == r;

// Uniform tag sizes rule out one A-reference per real when B-references inject into the
// integers: an encoding pinning each tag's pool to the same cardinality would make these
// axioms inconsistent and certify assert false. Ref's uninterpreted token component leaves
// each pool's cardinality unpinned; both solvers return unknown, and [reachable] is pinned
// never certified on either layout.
procedure probe(h : Heap) {
  check [reachable]: false;
};
