program Core;
// Heap.new can return the next reference. A client cannot predict it before allocating.
procedure probe(h : Heap, t : Tag, out predicted : Ref) {
  predicted := |$__heap.fresh|(h, t);
};
