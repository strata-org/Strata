program Core;
const T : Tag;
function ticket(x : real) : Ref;
function value(r : Ref) : real;
axiom [distinctTicket] (x : real) { value(ticket(x)) }: value(ticket(x)) == x;
axiom [ticketTag] (x : real) { Ref.tag(ticket(x)) }: Ref.tag(ticket(x)) == T;

// UnsoundLowering with integer slots at T (fixed). Decoding needs one T-reference per real.
// The source admits every ticket and reaches false. Countably many slots cannot admit them all.
// Restricting Ref quantifiers would still admit this witness. It binds only real and never uses h.
procedure probe(inout h : Heap) {
  assert [reachable]: false;
};
