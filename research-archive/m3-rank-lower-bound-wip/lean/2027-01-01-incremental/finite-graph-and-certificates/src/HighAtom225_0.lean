import CandidateAtoms
import HighCanonLists
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
def HighAtom225_0_keys : List Nat := [9084063,9116831,2923679,2956447,11410591,9088159,9120927,2927775,2960543,11414687,472223,9090207,9122975,2929823,2962591,11416735,9091231,9123999,2930847,2963615,11417759,9096351,9129119,2935967,2968735,11422879,13325471,7132319,7165087,15619231,7133343,7166111,15620255,4023455,12477599,12478623]
theorem HighAtom225_0_keys_eq : (highAtAPruned (Counts.mk 2 2 5) [7,11]).map (Graph.key (Counts.mk 2 2 5))=HighAtom225_0_keys := by decide
theorem HighAtom225_0_word0 : candidateAtomWord (Counts.mk 2 2 5) HighAtom225_0_keys (Atom.plane 1 2 4) = 0x400 := by decide
theorem HighAtom225_0_word1 : candidateAtomWord (Counts.mk 2 2 5) HighAtom225_0_keys (Atom.plane 0 2 0) = 0x67fe0fbff := by decide
def HighAtom225_0_W : List (CandidateAtomWitness (Counts.mk 2 2 5) HighAtom225_0_keys .high) := [⟨(Atom.plane 1 2 4),0x400,by decide,HighAtom225_0_word0⟩,⟨(Atom.plane 0 2 0),0x67fe0fbff,by decide,HighAtom225_0_word1⟩]
theorem HighAtom225_0_mask : andMasks HighAtom225_0_keys.length (HighAtom225_0_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom225_0_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 2 2 5) [7,11]) :
    acceptKey (Counts.mk 2 2 5) (g.key (Counts.mk 2 2 5))=false :=
  high_candidate_atoms_cover (Counts.mk 2 2 5) [7,11] HighAtom225_0_keys HighAtom225_0_keys_eq HighAtom225_0_W HighAtom225_0_mask g hg
#print axioms HighAtom225_0_cover
end M3Graph

