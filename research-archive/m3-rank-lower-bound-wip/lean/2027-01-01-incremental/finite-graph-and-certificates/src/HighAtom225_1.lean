import CandidateAtoms
import HighCanonLists
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
def HighAtom225_1_keys : List Nat := [4562583,4628119,13049495,4824727,4890263,13311639,7118487,7151255,7216791,8859287,9121431,2928279,2961047,3026583,8861335,9123479,2930327,2963095,3028631,4831895,4897431,13318807,7125655,7158423,7223959,9129623,2936471,2969239,3034775,9131671,2938519,2971287,3036823,7133847,7166615,7232151,4023959,4089495,4090519]
theorem HighAtom225_1_keys_eq : (highAtAPruned (Counts.mk 2 2 5) [7,25]).map (Graph.key (Counts.mk 2 2 5))=HighAtom225_1_keys := by decide
theorem HighAtom225_1_word0 : candidateAtomWord (Counts.mk 2 2 5) HighAtom225_1_keys (Atom.plane 2 1 1) = 0x244410840 := by decide
theorem HighAtom225_1_word1 : candidateAtomWord (Counts.mk 2 2 5) HighAtom225_1_keys (Atom.plane 1 0 0) = 0x702238c63f := by decide
def HighAtom225_1_W : List (CandidateAtomWitness (Counts.mk 2 2 5) HighAtom225_1_keys .high) := [⟨(Atom.plane 2 1 1),0x244410840,by decide,HighAtom225_1_word0⟩,⟨(Atom.plane 1 0 0),0x702238c63f,by decide,HighAtom225_1_word1⟩]
theorem HighAtom225_1_mask : andMasks HighAtom225_1_keys.length (HighAtom225_1_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom225_1_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 2 2 5) [7,25]) :
    acceptKey (Counts.mk 2 2 5) (g.key (Counts.mk 2 2 5))=false :=
  high_candidate_atoms_cover (Counts.mk 2 2 5) [7,25] HighAtom225_1_keys HighAtom225_1_keys_eq HighAtom225_1_W HighAtom225_1_mask g hg
#print axioms HighAtom225_1_cover
end M3Graph

