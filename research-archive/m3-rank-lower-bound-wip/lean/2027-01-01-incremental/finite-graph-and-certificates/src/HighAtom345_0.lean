import CandidateAtoms
import HighCanonLists
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
def HighAtom345_0_keys : List Nat := []
theorem HighAtom345_0_keys_eq : (highAtAPruned (Counts.mk 3 4 5) [7,11,19]).map (Graph.key (Counts.mk 3 4 5))=HighAtom345_0_keys := by decide
def HighAtom345_0_W : List (CandidateAtomWitness (Counts.mk 3 4 5) HighAtom345_0_keys .high) := []
theorem HighAtom345_0_mask : andMasks HighAtom345_0_keys.length (HighAtom345_0_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom345_0_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 3 4 5) [7,11,19]) :
    acceptKey (Counts.mk 3 4 5) (g.key (Counts.mk 3 4 5))=false :=
  high_candidate_atoms_cover (Counts.mk 3 4 5) [7,11,19] HighAtom345_0_keys HighAtom345_0_keys_eq HighAtom345_0_W HighAtom345_0_mask g hg
#print axioms HighAtom345_0_cover
end M3Graph

