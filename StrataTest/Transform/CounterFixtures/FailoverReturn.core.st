program Core;

// Seeded bug: electPrimary promotes a replacement without demoting the old leader, violating
// [oneLeaderAfter]; pinned unknown deductively and a definite failure in bug-finding mode
// (CounterPipelineBattery.lean). FailoverReturnFixed is the repair.

const Tag.Server : Tag;


procedure electPrimary(inout h : Heap, inout primaries : Map Ref bool, leader : Ref, out replacement : Ref) spec {
  requires [leaderExists]: Heap.allocated(h,leader);
  requires [oldLeaderIsPrimary]: primaries[leader];
  requires [oneLeaderBefore]: forall a : Ref, b : Ref :: primaries[a] && primaries[b] ==> a == b;
  ensures [replacementIsPrimary]: primaries[replacement];
  ensures [oneLeaderAfter]: forall a : Ref, b : Ref :: primaries[a] && primaries[b] ==> a == b;
} {

  call Heap.new(inout h,Tag.Server,out replacement);
  primaries := primaries[replacement := true];
};
