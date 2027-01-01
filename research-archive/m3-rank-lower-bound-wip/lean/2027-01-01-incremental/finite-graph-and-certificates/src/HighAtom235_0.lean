import CandidateAtoms
import HighCanonLists
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
def HighAtom235_0_keys : List Nat := [697998495,699047071,1774886047,698031263,699079839,1774918815,1305255071,1305287839,698002591,699051167,1774890143,698035359,699083935,1774922911,1305259167,1305291935,1237791903,699053215,698037407,699085983,1774924959,1305293983,698005663,699054239,1774893215,698038431,1305262239,698010783,699059359,1774898335,698043551,699092127,1774931103,1305267359,1305300127,966481055,967529631,2043368607,497865887,1573737631,497866911,1573705887,1338860703]
theorem HighAtom235_0_keys_eq : (highAtAPruned (Counts.mk 2 3 5) [7,11]).map (Graph.key (Counts.mk 2 3 5))=HighAtom235_0_keys := by decide
theorem HighAtom235_0_word0 : candidateAtomWord (Counts.mk 2 3 5) HighAtom235_0_keys (Atom.plane 1 2 4) = 0x0 := by decide
def HighAtom235_0_W : List (CandidateAtomWitness (Counts.mk 2 3 5) HighAtom235_0_keys .high) := [⟨(Atom.plane 1 2 4),0x0,by decide,HighAtom235_0_word0⟩]
theorem HighAtom235_0_mask : andMasks HighAtom235_0_keys.length (HighAtom235_0_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom235_0_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 2 3 5) [7,11]) :
    acceptKey (Counts.mk 2 3 5) (g.key (Counts.mk 2 3 5))=false :=
  high_candidate_atoms_cover (Counts.mk 2 3 5) [7,11] HighAtom235_0_keys HighAtom235_0_keys_eq HighAtom235_0_W HighAtom235_0_mask g hg
#print axioms HighAtom235_0_cover
end M3Graph

