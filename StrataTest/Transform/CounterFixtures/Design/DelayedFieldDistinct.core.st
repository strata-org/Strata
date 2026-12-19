program Core;

// Hoisting generated field-id distinctness would prove these spoofed keys differ before
// their own distinct declaration says so. Rejected before verification by the
// reserved-names rule — no client name may start with `$__` ("the name
// $__heap.$fieldId.x starts with `$__`") — and by the fields-are-API-only rule, since the
// program declares, axiomatizes and compares field ids.

const x : Field int;
const y : Field int;
const kx : FieldId;
const ky : FieldId;
axiom [keyX]: Field.id(x) == kx;
axiom [keyY]: Field.id(y) == ky;
distinct [usedKeys]: [kx, ky];
const |$__heap.$fieldId.x| : FieldId;
const |$__heap.$fieldId.y| : FieldId;
procedure checkKeys(inout h : Heap) {
  check [earlyKeys]: |$__heap.$fieldId.x| != |$__heap.$fieldId.y|;
};
distinct [|$__heap.$fieldIds|]: [|$__heap.$fieldId.x|, |$__heap.$fieldId.y|];
