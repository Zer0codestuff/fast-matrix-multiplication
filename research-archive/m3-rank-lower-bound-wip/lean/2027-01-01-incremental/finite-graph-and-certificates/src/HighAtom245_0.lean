import CandidateAtoms
import HighCanonLists
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
def HighAtom245_0_keys : List Nat := [185651076255,185650060447,185651080351,185650064543]
theorem HighAtom245_0_keys_eq : (highAtAPruned (Counts.mk 2 4 5) [7,11]).map (Graph.key (Counts.mk 2 4 5))=HighAtom245_0_keys := by decide
theorem HighAtom245_0_word0 : candidateAtomWord (Counts.mk 2 4 5) HighAtom245_0_keys (Atom.plane 0 1 1) = 0x0 := by decide
def HighAtom245_0_W : List (CandidateAtomWitness (Counts.mk 2 4 5) HighAtom245_0_keys .high) := [⟨(Atom.plane 0 1 1),0x0,by decide,HighAtom245_0_word0⟩]
theorem HighAtom245_0_mask : andMasks HighAtom245_0_keys.length (HighAtom245_0_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom245_0_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 2 4 5) [7,11]) :
    acceptKey (Counts.mk 2 4 5) (g.key (Counts.mk 2 4 5))=false :=
  high_candidate_atoms_cover (Counts.mk 2 4 5) [7,11] HighAtom245_0_keys HighAtom245_0_keys_eq HighAtom245_0_W HighAtom245_0_mask g hg
#print axioms HighAtom245_0_cover
end M3Graph

