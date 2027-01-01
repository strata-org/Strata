program Core;

// Probes representing allocator state by a tag-blind counter: adding tag t can erase
// state that adding u preserves, which a counter cannot show. Alloc is internal to the
// heap elaboration, not client syntax, so the reader rejects the file before
// verification ("Undeclared type or category Alloc").

procedure Probe(a : Alloc, b : Alloc, t : Tag, u : Tag) {
  assume [equalAfterT]: Alloc.add(a,t) == Alloc.add(b,t);
  check [equalAfterU]: Alloc.add(a,u) == Alloc.add(b,u);
};
