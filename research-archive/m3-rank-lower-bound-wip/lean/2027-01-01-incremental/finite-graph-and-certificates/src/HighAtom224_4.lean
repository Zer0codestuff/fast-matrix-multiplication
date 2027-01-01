import CandidateAtoms
import HighCanonLists
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
def HighAtom224_4_keys : List Nat := []
theorem HighAtom224_4_keys_eq : (highAtAPruned (Counts.mk 2 2 4) [7,7]).map (Graph.key (Counts.mk 2 2 4))=HighAtom224_4_keys := by decide
def HighAtom224_4_W : List (CandidateAtomWitness (Counts.mk 2 2 4) HighAtom224_4_keys .high) := []
theorem HighAtom224_4_mask : andMasks HighAtom224_4_keys.length (HighAtom224_4_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom224_4_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 2 2 4) [7,7]) :
    acceptKey (Counts.mk 2 2 4) (g.key (Counts.mk 2 2 4))=false :=
  high_candidate_atoms_cover (Counts.mk 2 2 4) [7,7] HighAtom224_4_keys HighAtom224_4_keys_eq HighAtom224_4_W HighAtom224_4_mask g hg
#print axioms HighAtom224_4_cover
end M3Graph

