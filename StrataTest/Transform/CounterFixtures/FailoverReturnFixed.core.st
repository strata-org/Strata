program Core;

// Repair of FailoverReturn: the old leader is demoted first; both postconditions are pinned
// to pass (CounterPipelineBattery.lean).

const Tag.Server : Tag;


procedure electPrimary(inout h : Heap, inout primaries : Map Ref bool, leader : Ref, out replacement : Ref) spec {
  requires [leaderExists]: Heap.allocated(h,leader);
  requires [oldLeaderIsPrimary]: primaries[leader];
  requires [oneLeaderBefore]: forall a : Ref, b : Ref :: primaries[a] && primaries[b] ==> a == b;
  ensures [replacementIsPrimary]: primaries[replacement];
  ensures [oneLeaderAfter]: forall a : Ref, b : Ref :: primaries[a] && primaries[b] ==> a == b;
} {

  call Heap.new(inout h,Tag.Server,out replacement);
  primaries := primaries[leader := false];
  primaries := primaries[replacement := true];
};
