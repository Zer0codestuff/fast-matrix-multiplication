import CandidateAtoms
import HighCanonLists
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
def HighAtom335_1_keys : List Nat := [91055572319,365967033695,125515973983,91056620895,365968082271,125517022559,110487782751,247927784799,91055670623,365967131999,125516072287,91056719199,110487881055,290809627999,187798570335,290809660767,180282508639]
theorem HighAtom335_1_keys_eq : (highAtAPruned (Counts.mk 3 3 5) [7,11,21]).map (Graph.key (Counts.mk 3 3 5))=HighAtom335_1_keys := by decide
theorem HighAtom335_1_word0 : candidateAtomWord (Counts.mk 3 3 5) HighAtom335_1_keys (Atom.plane 1 2 3) = 0x0 := by decide
def HighAtom335_1_W : List (CandidateAtomWitness (Counts.mk 3 3 5) HighAtom335_1_keys .high) := [⟨(Atom.plane 1 2 3),0x0,by decide,HighAtom335_1_word0⟩]
theorem HighAtom335_1_mask : andMasks HighAtom335_1_keys.length (HighAtom335_1_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom335_1_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 3 3 5) [7,11,21]) :
    acceptKey (Counts.mk 3 3 5) (g.key (Counts.mk 3 3 5))=false :=
  high_candidate_atoms_cover (Counts.mk 3 3 5) [7,11,21] HighAtom335_1_keys HighAtom335_1_keys_eq HighAtom335_1_W HighAtom335_1_mask g hg
#print axioms HighAtom335_1_cover
end M3Graph

