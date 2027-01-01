import CandidateAtoms
import HighCanonLists
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
def HighAtom335_0_keys : List Nat := [520645690495,91089192063,91056686207,91090240639,400394994815,385366803583,91055670399,91089224831,400393979007,91056718975,385365787775,340265714815,325237523583,325236507775,317721461887]
theorem HighAtom335_0_keys_eq : (highAtAPruned (Counts.mk 3 3 5) [7,11,19]).map (Graph.key (Counts.mk 3 3 5))=HighAtom335_0_keys := by decide
theorem HighAtom335_0_word0 : candidateAtomWord (Counts.mk 3 3 5) HighAtom335_0_keys (Atom.plane 0 2 0) = 0x0 := by decide
def HighAtom335_0_W : List (CandidateAtomWitness (Counts.mk 3 3 5) HighAtom335_0_keys .high) := [⟨(Atom.plane 0 2 0),0x0,by decide,HighAtom335_0_word0⟩]
theorem HighAtom335_0_mask : andMasks HighAtom335_0_keys.length (HighAtom335_0_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom335_0_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 3 3 5) [7,11,19]) :
    acceptKey (Counts.mk 3 3 5) (g.key (Counts.mk 3 3 5))=false :=
  high_candidate_atoms_cover (Counts.mk 3 3 5) [7,11,19] HighAtom335_0_keys HighAtom335_0_keys_eq HighAtom335_0_W HighAtom335_0_mask g hg
#print axioms HighAtom335_0_cover
end M3Graph

