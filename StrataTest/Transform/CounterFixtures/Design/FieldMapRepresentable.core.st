program Core;

// The split supplies a backing map for f even when no source map value represents all
// reads of f; leaking that map would witness the client's exists. Admitted;
// [representable] is pinned to keep its counterexample (sat or unknown, never certified)
// on both layouts.

const f : Field int;

procedure probe(h : Heap) {
  check [representable]: exists m : Map Ref int :: forall r : Ref ::
    mapConst<Ref>(true)[r] ==> m[r] == Heap.read(h, r, f);
};
