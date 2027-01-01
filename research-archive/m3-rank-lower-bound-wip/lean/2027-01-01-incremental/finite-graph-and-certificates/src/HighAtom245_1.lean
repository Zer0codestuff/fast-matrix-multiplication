import CandidateAtoms
import HighCanonLists
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
def HighAtom245_1_keys : List Nat := [65323605655,65390714519,65323867799,65390976663]
theorem HighAtom245_1_keys_eq : (highAtAPruned (Counts.mk 2 4 5) [7,25]).map (Graph.key (Counts.mk 2 4 5))=HighAtom245_1_keys := by decide
theorem HighAtom245_1_word0 : candidateAtomWord (Counts.mk 2 4 5) HighAtom245_1_keys (Atom.plane 0 1 0) = 0x0 := by decide
def HighAtom245_1_W : List (CandidateAtomWitness (Counts.mk 2 4 5) HighAtom245_1_keys .high) := [⟨(Atom.plane 0 1 0),0x0,by decide,HighAtom245_1_word0⟩]
theorem HighAtom245_1_mask : andMasks HighAtom245_1_keys.length (HighAtom245_1_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom245_1_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 2 4 5) [7,25]) :
    acceptKey (Counts.mk 2 4 5) (g.key (Counts.mk 2 4 5))=false :=
  high_candidate_atoms_cover (Counts.mk 2 4 5) [7,25] HighAtom245_1_keys HighAtom245_1_keys_eq HighAtom245_1_W HighAtom245_1_mask g hg
#print axioms HighAtom245_1_cover
end M3Graph

