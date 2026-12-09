program Core;

datatype Payload () { Empty() };
const slot : Field Payload;

// The call runs in early's factory. Only later's own entry sees Choice's constructor laws.
procedure early(inout h : Heap) { call later(); };
datatype Choice () { Red(), Blue() };
procedure later() { assert [distinctColors]: Red() != Blue(); };
