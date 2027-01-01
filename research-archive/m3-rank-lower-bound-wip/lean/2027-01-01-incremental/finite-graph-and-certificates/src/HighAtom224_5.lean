import CandidateAtoms
import HighCanonLists
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
def HighAtom224_5_keys : List Nat := [545695,549791,168863,172959,705439,812447,292255,431519,435615,308639,968095,316831,320927,292511,431775,435871,308895,968351,317087,321183,169887,173983,706463,240031,113055,772511,121247,125343,113311,772767,121503,125599,707487,384159,388255,60831]
theorem HighAtom224_5_keys_eq : (highAtAPruned (Counts.mk 2 2 4) [7,11]).map (Graph.key (Counts.mk 2 2 4))=HighAtom224_5_keys := by decide
theorem HighAtom224_5_word0 : candidateAtomWord (Counts.mk 2 2 4) HighAtom224_5_keys (Atom.plane 2 0 0) = 0x22f02040 := by decide
theorem HighAtom224_5_word1 : candidateAtomWord (Counts.mk 2 2 4) HighAtom224_5_keys (Atom.plane 2 0 1) = 0x111030620 := by decide
def HighAtom224_5_W : List (CandidateAtomWitness (Counts.mk 2 2 4) HighAtom224_5_keys .high) := [⟨(Atom.plane 2 0 0),0x22f02040,by decide,HighAtom224_5_word0⟩,⟨(Atom.plane 2 0 1),0x111030620,by decide,HighAtom224_5_word1⟩]
theorem HighAtom224_5_mask : andMasks HighAtom224_5_keys.length (HighAtom224_5_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom224_5_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 2 2 4) [7,11]) :
    acceptKey (Counts.mk 2 2 4) (g.key (Counts.mk 2 2 4))=false :=
  high_candidate_atoms_cover (Counts.mk 2 2 4) [7,11] HighAtom224_5_keys HighAtom224_5_keys_eq HighAtom224_5_W HighAtom224_5_mask g hg
#print axioms HighAtom224_5_cover
end M3Graph

