program Core;

// At the split's private field type, force would equal its own negation unless a Boolean map
// records which reads agree at key. allBut(p,key) protects just that cell, so this map can
// witness the frame test for every p; the source may lack such a map. Rejected before
// verification by the fields-are-API-only rule, since force, allBut and [A] bind or take
// field ids ("function allBut: a parameter or the result stores a field id").

rec function force<a>(n : int) : a -> bool decreases n {
  fun x : a =>
    if (forall u : Map Ref (Map FieldId a), v : Map Ref (Map FieldId a), key : FieldId ::
          exists m : Map Ref bool :: forall r : Ref :: mapConst<Ref>(true)[r] ==>
            (m[r] == (u[r][key] == v[r][key])))
    then true else !((force(n))(x))
};

function allBut(o : Ref, k : FieldId) : Locs;

lemma [A]: forall h1 : Heap, h2 : Heap, key : FieldId ::
  (forall p : Ref :: mapConst<Ref>(true)[p] ==>
    (forall o : Ref :: mapConst<Ref>(true)[o] ==>
      (forall j : FieldId :: Locs.mem(allBut(p,key),o,j) == (p != o || j != key)))) ==>
  (exists m : Map Ref bool :: forall p : Ref :: mapConst<Ref>(true)[p] ==>
    (m[p] == Heap.onlyModifies(h1,h2,allBut(p,key))));
