import CandidateAtoms
import HighCanonLists
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
def HighAtom235_1_keys : List Nat := [429235863,430284439,432381591,429301399,430349975,432447127,966205079,967253655,969350807,429498007,430546583,432643735,429563543,430612119,432709271,966467223,967515799,969612951,497852055,499949207,499981975,697773719,698822295,700919447,698035863,699084439,701181591,697775767,698824343,700921495,698037911,699086487,701183639,429505175,430553751,432650903,429570711,430619287,432716439,966474391,497859223,499956375,698044055,699092631,701189783,698046103,699094679,701191831,497867415,499964567]
theorem HighAtom235_1_keys_eq : (highAtAPruned (Counts.mk 2 3 5) [7,25]).map (Graph.key (Counts.mk 2 3 5))=HighAtom235_1_keys := by decide
theorem HighAtom235_1_word0 : candidateAtomWord (Counts.mk 2 3 5) HighAtom235_1_keys (Atom.plane 2 1 1) = 0x30300000c0000 := by decide
theorem HighAtom235_1_word1 : candidateAtomWord (Counts.mk 2 3 5) HighAtom235_1_keys (Atom.plane 0 1 0) = 0xfc01ffe00000 := by decide
def HighAtom235_1_W : List (CandidateAtomWitness (Counts.mk 2 3 5) HighAtom235_1_keys .high) := [⟨(Atom.plane 2 1 1),0x30300000c0000,by decide,HighAtom235_1_word0⟩,⟨(Atom.plane 0 1 0),0xfc01ffe00000,by decide,HighAtom235_1_word1⟩]
theorem HighAtom235_1_mask : andMasks HighAtom235_1_keys.length (HighAtom235_1_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom235_1_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 2 3 5) [7,25]) :
    acceptKey (Counts.mk 2 3 5) (g.key (Counts.mk 2 3 5))=false :=
  high_candidate_atoms_cover (Counts.mk 2 3 5) [7,25] HighAtom235_1_keys HighAtom235_1_keys_eq HighAtom235_1_W HighAtom235_1_mask g hg
#print axioms HighAtom235_1_cover
end M3Graph

