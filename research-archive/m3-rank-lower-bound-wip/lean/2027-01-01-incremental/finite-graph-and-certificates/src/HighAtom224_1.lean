import CandidateAtoms
import HighCanonLists
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
def HighAtom224_1_keys : List Nat := [152367,156463,561967,566063,574255,705327,185135,189231,25903,91439,156975,222511,95535,562479,628015,566575,632111,111919,574767,640303,705839,771375,185647,189743,255279,95791,562735,628271,566831,632367,112175,575023,640559,706095,771631,185903,251439,189999,562991,567087,575279,706351,186159,190255,829743,309551,837935,969007,448815,452911,309807,838191,969263,449071,453167,576303,707375,187183,191279,449583,515119,453679,519215,257327]
theorem HighAtom224_1_keys_eq : (highAtAPruned (Counts.mk 2 2 4) [3,7]).map (Graph.key (Counts.mk 2 2 4))=HighAtom224_1_keys := by decide
theorem HighAtom224_1_word0 : candidateAtomWord (Counts.mk 2 2 4) HighAtom224_1_keys (Atom.plane 1 2 3) = 0x2001f03 := by decide
theorem HighAtom224_1_word1 : candidateAtomWord (Counts.mk 2 2 4) HighAtom224_1_keys (Atom.plane 1 0 0) = 0xffffffea94d4a1fc := by decide
theorem HighAtom224_1_word2 : candidateAtomWord (Counts.mk 2 2 4) HighAtom224_1_keys (Atom.plane 0 2 0) = 0x9fa7ffd04bfffcff := by decide
def HighAtom224_1_W : List (CandidateAtomWitness (Counts.mk 2 2 4) HighAtom224_1_keys .high) := [⟨(Atom.plane 1 2 3),0x2001f03,by decide,HighAtom224_1_word0⟩,⟨(Atom.plane 1 0 0),0xffffffea94d4a1fc,by decide,HighAtom224_1_word1⟩,⟨(Atom.plane 0 2 0),0x9fa7ffd04bfffcff,by decide,HighAtom224_1_word2⟩]
theorem HighAtom224_1_mask : andMasks HighAtom224_1_keys.length (HighAtom224_1_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom224_1_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 2 2 4) [3,7]) :
    acceptKey (Counts.mk 2 2 4) (g.key (Counts.mk 2 2 4))=false :=
  high_candidate_atoms_cover (Counts.mk 2 2 4) [3,7] HighAtom224_1_keys HighAtom224_1_keys_eq HighAtom224_1_W HighAtom224_1_mask g hg
#print axioms HighAtom224_1_cover
end M3Graph

