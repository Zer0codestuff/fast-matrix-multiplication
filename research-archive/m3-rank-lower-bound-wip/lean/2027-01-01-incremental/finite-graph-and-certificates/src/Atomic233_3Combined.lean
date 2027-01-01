import FastMatch
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
def Atomic233_3_val0 : Nat := 0x0
theorem Atomic233_3_word0 : atomWord ns233 3 (Atom.matchOK) = Atomic233_3_val0 := by apply atomMatch_zero; decide
def Atomic233_3_W : List (AtomWitness ns233 3 .low) := [
⟨(Atom.matchOK),Atomic233_3_val0,by decide,Atomic233_3_word0⟩]
theorem Atomic233_3_mask :
    andMasks (2^suffixBits ns233) (Atomic233_3_W.map AtomWitness.value) &&&
      (BExp.full (2^suffixBits ns233) ^^^ keyMask (sliceKeys ns233 3 (orbitKeys ns233 old233)))=0 := by decide
theorem Atomic233_3_cover (g : Graph) (hb : g.bounded ns233=true) (hab : g.ab=3)
    (ha : lowKey ns233 (g.key ns233)=true) :
    ∃ h∈old233, RelabelEquiv ns233 g h :=
  orbit_key_cover ns233 old233 g hb
    (atom_certificate ns233 3 .low Atomic233_3_W (orbitKeys ns233 old233) Atomic233_3_mask
      g hb hab (Atom.Holds.low ns233 _ ha))
#print axioms Atomic233_3_cover
end M3Graph

