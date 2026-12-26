program Core;

const Account.number : Field int;
const Account.number_id : FieldId;
axiom [Account.numberId]: Field.id(Account.number) == Account.number_id;
const Account.balance : Field int;
const Account.balance_id : FieldId;
axiom [Account.balanceId]: Field.id(Account.balance) == Account.balance_id;
distinct [fieldIds]: [Account.number_id, Account.balance_id];
const Tag.Account : Tag;

procedure openBundle(inout h : Heap, inout members : Map Ref bool, firstNumber : int, out checking : Ref, out savings : Ref) spec {
  requires [membersAreLive]: forall a : Ref :: members[a] ==> Heap.allocated(h,a);
  requires [uniqueBefore]: forall a : Ref, b : Ref ::
    members[a] && members[b] && Heap.read(h,a,Account.number) == Heap.read(h,b,Account.number) ==> a == b;
  requires [numbersFree]: forall a : Ref :: members[a] ==>
    (Heap.read(h,a,Account.number) != firstNumber && Heap.read(h,a,Account.number) != int.add(firstNumber,1));
  ensures [bothRegistered]: members[checking] && members[savings];
  ensures [uniqueAfter]: forall a : Ref, b : Ref ::
    members[a] && members[b] && Heap.read(h,a,Account.number) == Heap.read(h,b,Account.number) ==> a == b;
} {
  call Heap.new(inout h,Tag.Account,out checking);
  h := Heap.write(h,checking,Account.number,firstNumber);
  h := Heap.write(h,checking,Account.balance,0);
  members := members[checking := true];
  call Heap.new(inout h,Tag.Account,out savings);
  h := Heap.write(h,savings,Account.number,int.add(firstNumber,1));
  h := Heap.write(h,savings,Account.balance,0);
  members := members[savings := true];
};
