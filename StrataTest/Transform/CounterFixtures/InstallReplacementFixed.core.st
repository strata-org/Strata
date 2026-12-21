program Core;

// ---- Per program: fields, field ids, tags ----
const Account.number : Field int;
const Account.balance : Field int;
const Account.numberId : FieldId;
const Account.balanceId : FieldId;
axiom [Account.numberIdDef]: Field.id(Account.number) == Account.numberId;
axiom [Account.balanceIdDef]: Field.id(Account.balance) == Account.balanceId;
distinct [Account.fieldIds]: [Account.numberId, Account.balanceId];
const Tag.Account : Tag;

procedure replaceAccount(inout h : Heap, inout members : Map Ref bool, current : Ref, out replacement : Ref)
spec {
  requires [currentRegistered]: members[current];
  requires [registeredLive]: forall p : Ref :: members[p] ==> Heap.allocated(h,p);
  requires [uniqueBefore]: forall p : Ref, q : Ref :: (members[p] && members[q] && Heap.read(h,p,Account.number) == Heap.read(h,q,Account.number)) ==> p == q;
  ensures [uniqueAfter]: forall p : Ref, q : Ref :: (members[p] && members[q] && Heap.read(h,p,Account.number) == Heap.read(h,q,Account.number)) ==> p == q;
}
{
  call Heap.new(inout h,Tag.Account,out replacement);
  h := Heap.write(h,replacement,Account.number,Heap.read(h,current,Account.number));
  members := members[current := false];
  members := members[replacement := true];
};
