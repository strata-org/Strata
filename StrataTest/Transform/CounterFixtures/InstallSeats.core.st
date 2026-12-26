program Core;

const Tag.Seat : Tag;
const Seat.holder : Field int;
const Seat.holder_id : FieldId;
axiom [Seat.holderId]: Field.id(Seat.holder) == Seat.holder_id;

// Install replacement seats. 0 is the distinguished unreserved status.
function isUnreserved(h:Heap,s:Ref):bool {Heap.allocated(h,s) && Ref.tag(s) == Tag.Seat && Heap.read(h,s,Seat.holder) == 0}
// The guarded-quantifier check does not look through `isUnreserved`: the
// existential carries its own Heap.allocated guards.
function canSeatPair(h:Heap):bool {exists p:Ref,q:Ref :: Heap.allocated(h,p) && Heap.allocated(h,q) && p != q && isUnreserved(h,p) && isUnreserved(h,q)}
procedure addTwoSeats(inout h:Heap) spec {
  ensures [haveTwoOpenSeats]: canSeatPair(h);
} {
  var s:Ref;
  call Heap.new(inout h,Tag.Seat,out s);
  h := Heap.write(h,s,Seat.holder,0);
  call Heap.new(inout h,Tag.Seat,out s);
  h := Heap.write(h,s,Seat.holder,0);
};
