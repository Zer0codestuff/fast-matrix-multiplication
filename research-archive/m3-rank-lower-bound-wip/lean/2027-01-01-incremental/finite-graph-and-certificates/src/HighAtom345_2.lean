import CandidateAtoms
import HighCanonLists
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
def HighAtom345_2_keys : List Nat := []
theorem HighAtom345_2_keys_eq : (highAtAPruned (Counts.mk 3 4 5) [7,11,28]).map (Graph.key (Counts.mk 3 4 5))=HighAtom345_2_keys := by decide
def HighAtom345_2_W : List (CandidateAtomWitness (Counts.mk 3 4 5) HighAtom345_2_keys .high) := []
theorem HighAtom345_2_mask : andMasks HighAtom345_2_keys.length (HighAtom345_2_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom345_2_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 3 4 5) [7,11,28]) :
    acceptKey (Counts.mk 3 4 5) (g.key (Counts.mk 3 4 5))=false :=
  high_candidate_atoms_cover (Counts.mk 3 4 5) [7,11,28] HighAtom345_2_keys HighAtom345_2_keys_eq HighAtom345_2_W HighAtom345_2_mask g hg
#print axioms HighAtom345_2_cover
end M3Graph

