import Atoms
namespace M3Graph
def firstMatchWord (s : Counts) (ab : Nat) : Nat :=
  let o := Ops.packed (2^suffixBits s)
  let e := edgeVal o s (sliceInput s ab)
  o.any (Signal.matchLists (vertices s 0) (vertices s 1) (s.a+s.b-3))
    (fun m => o.all m fun ij => e 0 ij.1 1 ij.2)

theorem atomMatch_zero (s : Counts) (ab : Nat) (h : firstMatchWord s ab=0) :
    atomWord s ab .matchOK=0 := by
  change firstMatchWord s ab &&& _ = 0
  rw [h]
  simp

end M3Graph
