import CandidateAtoms
import HighCanonLists
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
def HighAtom335_2_keys : List Nat := [91055443291,91088997723,125515844955,91056491867,91090046299,125516893531,110487653723,110488702299,91055574363,91089128795,125515976027,91056622939,91090177371,125517024603,110487784795,110488833371,91055836507,91089390939,125516238171,91056885083,91090439515,125517286747,110488046939,110489095515]
theorem HighAtom335_2_keys_eq : (highAtAPruned (Counts.mk 3 3 5) [7,11,28]).map (Graph.key (Counts.mk 3 3 5))=HighAtom335_2_keys := by decide
theorem HighAtom335_2_word0 : candidateAtomWord (Counts.mk 3 3 5) HighAtom335_2_keys (Atom.plane 1 0 2) = 0x0 := by decide
def HighAtom335_2_W : List (CandidateAtomWitness (Counts.mk 3 3 5) HighAtom335_2_keys .high) := [⟨(Atom.plane 1 0 2),0x0,by decide,HighAtom335_2_word0⟩]
theorem HighAtom335_2_mask : andMasks HighAtom335_2_keys.length (HighAtom335_2_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom335_2_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 3 3 5) [7,11,28]) :
    acceptKey (Counts.mk 3 3 5) (g.key (Counts.mk 3 3 5))=false :=
  high_candidate_atoms_cover (Counts.mk 3 3 5) [7,11,28] HighAtom335_2_keys HighAtom335_2_keys_eq HighAtom335_2_W HighAtom335_2_mask g hg
#print axioms HighAtom335_2_cover
end M3Graph

