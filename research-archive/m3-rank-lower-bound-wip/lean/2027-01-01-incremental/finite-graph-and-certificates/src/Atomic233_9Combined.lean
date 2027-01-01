import FastMatch
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
def Atomic233_9_val0 : Nat := 0x0
theorem Atomic233_9_word0 : atomWord ns233 9 (Atom.matchOK) = Atomic233_9_val0 := by apply atomMatch_zero; decide
def Atomic233_9_W : List (AtomWitness ns233 9 .low) := [
⟨(Atom.matchOK),Atomic233_9_val0,by decide,Atomic233_9_word0⟩]
theorem Atomic233_9_mask :
    andMasks (2^suffixBits ns233) (Atomic233_9_W.map AtomWitness.value) &&&
      (BExp.full (2^suffixBits ns233) ^^^ keyMask (sliceKeys ns233 9 (orbitKeys ns233 old233)))=0 := by decide
theorem Atomic233_9_cover (g : Graph) (hb : g.bounded ns233=true) (hab : g.ab=9)
    (ha : lowKey ns233 (g.key ns233)=true) :
    ∃ h∈old233, RelabelEquiv ns233 g h :=
  orbit_key_cover ns233 old233 g hb
    (atom_certificate ns233 9 .low Atomic233_9_W (orbitKeys ns233 old233) Atomic233_9_mask
      g hb hab (Atom.Holds.low ns233 _ ha))
#print axioms Atomic233_9_cover
end M3Graph

