program Core;

// A client names the private allocator witness to predict the next reference; the public
// reader declares no such name, so the file is refused before verification
// (HeapLayoutFacts.lean pins the refusal from the raw bytes).

// Heap.new can return the next reference. A client cannot predict it before allocating.
procedure probe(h : Heap, t : Tag, out predicted : Ref) {
  predicted := |$__heap.fresh|(h, t);
};
