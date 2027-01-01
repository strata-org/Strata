program Core;

// Seeded bug: the replacement copies current's number while current stays registered,
// violating [uniqueAfter]; pinned unknown in both deductive and bug-finding modes — the
// counterexample is not found within budget (CounterPipelineBattery.lean).
// InstallReplacementFixed is the repair.

// ---- Per program: fields, tags ----
const Account.number : Field int;
const Account.balance : Field int;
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
  members := members[replacement := true];
};
