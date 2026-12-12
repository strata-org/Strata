program Core;

datatype Payload () { Empty() };
const slot : Field Payload;

// Rejected by the type checker: early calls later, which is declared after it.
procedure early(inout h : Heap) { call later(); };
datatype Choice () { Red(), Blue() };
procedure later() { assert [distinctColors]: Red() != Blue(); };
