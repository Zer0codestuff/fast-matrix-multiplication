import CandidateAtoms
import HighCanonLists
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
def HighAtom345_1_keys : List Nat := [49921299694943]
theorem HighAtom345_1_keys_eq : (highAtAPruned (Counts.mk 3 4 5) [7,11,21]).map (Graph.key (Counts.mk 3 4 5))=HighAtom345_1_keys := by decide
theorem HighAtom345_1_word0 : candidateAtomWord (Counts.mk 3 4 5) HighAtom345_1_keys (Atom.plane 0 1 0) = 0x0 := by decide
def HighAtom345_1_W : List (CandidateAtomWitness (Counts.mk 3 4 5) HighAtom345_1_keys .high) := [⟨(Atom.plane 0 1 0),0x0,by decide,HighAtom345_1_word0⟩]
theorem HighAtom345_1_mask : andMasks HighAtom345_1_keys.length (HighAtom345_1_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom345_1_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 3 4 5) [7,11,21]) :
    acceptKey (Counts.mk 3 4 5) (g.key (Counts.mk 3 4 5))=false :=
  high_candidate_atoms_cover (Counts.mk 3 4 5) [7,11,21] HighAtom345_1_keys HighAtom345_1_keys_eq HighAtom345_1_W HighAtom345_1_mask g hg
#print axioms HighAtom345_1_cover
end M3Graph

