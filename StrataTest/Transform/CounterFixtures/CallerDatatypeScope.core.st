program Core;

// Refused before verification: early calls later, which is declared after it, and the
// type checker rejects a call to a later procedure outside a common procedure block: the
// definitions and datatypes a callee sees are always visible to its callers. Under
// migrateDeclOrder the program type checks and distinctColors verifies on the heap route;
// both are pinned in HeapLayoutFacts.lean.

datatype Payload () { Empty() };
const slot : Field Payload;

// Rejected by the type checker: early calls later, which is declared after it.
procedure early(inout h : Heap) { call later(); };
datatype Choice () { Red(), Blue() };
procedure later() { check [distinctColors]: Red() != Blue(); };
