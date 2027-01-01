import CandidateAtoms
import HighCanonLists
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
def HighAtom255_0_keys : List Nat := []
theorem HighAtom255_0_keys_eq : (highAtAPruned (Counts.mk 2 5 5) [7,11]).map (Graph.key (Counts.mk 2 5 5))=HighAtom255_0_keys := by decide
def HighAtom255_0_W : List (CandidateAtomWitness (Counts.mk 2 5 5) HighAtom255_0_keys .high) := []
theorem HighAtom255_0_mask : andMasks HighAtom255_0_keys.length (HighAtom255_0_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom255_0_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 2 5 5) [7,11]) :
    acceptKey (Counts.mk 2 5 5) (g.key (Counts.mk 2 5 5))=false :=
  high_candidate_atoms_cover (Counts.mk 2 5 5) [7,11] HighAtom255_0_keys HighAtom255_0_keys_eq HighAtom255_0_W HighAtom255_0_mask g hg
#print axioms HighAtom255_0_cover
def HighAtom255_1_keys : List Nat := []
theorem HighAtom255_1_keys_eq : (highAtAPruned (Counts.mk 2 5 5) [7,25]).map (Graph.key (Counts.mk 2 5 5))=HighAtom255_1_keys := by decide
def HighAtom255_1_W : List (CandidateAtomWitness (Counts.mk 2 5 5) HighAtom255_1_keys .high) := []
theorem HighAtom255_1_mask : andMasks HighAtom255_1_keys.length (HighAtom255_1_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom255_1_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 2 5 5) [7,25]) :
    acceptKey (Counts.mk 2 5 5) (g.key (Counts.mk 2 5 5))=false :=
  high_candidate_atoms_cover (Counts.mk 2 5 5) [7,25] HighAtom255_1_keys HighAtom255_1_keys_eq HighAtom255_1_W HighAtom255_1_mask g hg
#print axioms HighAtom255_1_cover
theorem HighAtom255_cover (g : Graph) (hg:g∈highCanonicalPruned (Counts.mk 2 5 5)) :
  acceptKey (Counts.mk 2 5 5) (g.key (Counts.mk 2 5 5))=false := by
  rcases List.mem_flatMap.mp hg with ⟨A,hA,hg⟩
  change A∈canonHitRows 2 5 at hA
  rw [canonRows25] at hA
  simp at hA
  rcases hA with h|h
  · subst A
    exact HighAtom255_0_cover g hg
  · subst A
    exact HighAtom255_1_cover g hg
#print axioms HighAtom255_cover
def HighAtom355_0_keys : List Nat := []
theorem HighAtom355_0_keys_eq : (highAtAPruned (Counts.mk 3 5 5) [7,11,19]).map (Graph.key (Counts.mk 3 5 5))=HighAtom355_0_keys := by decide
def HighAtom355_0_W : List (CandidateAtomWitness (Counts.mk 3 5 5) HighAtom355_0_keys .high) := []
theorem HighAtom355_0_mask : andMasks HighAtom355_0_keys.length (HighAtom355_0_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom355_0_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 3 5 5) [7,11,19]) :
    acceptKey (Counts.mk 3 5 5) (g.key (Counts.mk 3 5 5))=false :=
  high_candidate_atoms_cover (Counts.mk 3 5 5) [7,11,19] HighAtom355_0_keys HighAtom355_0_keys_eq HighAtom355_0_W HighAtom355_0_mask g hg
#print axioms HighAtom355_0_cover
def HighAtom355_1_keys : List Nat := []
theorem HighAtom355_1_keys_eq : (highAtAPruned (Counts.mk 3 5 5) [7,11,21]).map (Graph.key (Counts.mk 3 5 5))=HighAtom355_1_keys := by decide
def HighAtom355_1_W : List (CandidateAtomWitness (Counts.mk 3 5 5) HighAtom355_1_keys .high) := []
theorem HighAtom355_1_mask : andMasks HighAtom355_1_keys.length (HighAtom355_1_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom355_1_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 3 5 5) [7,11,21]) :
    acceptKey (Counts.mk 3 5 5) (g.key (Counts.mk 3 5 5))=false :=
  high_candidate_atoms_cover (Counts.mk 3 5 5) [7,11,21] HighAtom355_1_keys HighAtom355_1_keys_eq HighAtom355_1_W HighAtom355_1_mask g hg
#print axioms HighAtom355_1_cover
def HighAtom355_2_keys : List Nat := []
theorem HighAtom355_2_keys_eq : (highAtAPruned (Counts.mk 3 5 5) [7,11,28]).map (Graph.key (Counts.mk 3 5 5))=HighAtom355_2_keys := by decide
def HighAtom355_2_W : List (CandidateAtomWitness (Counts.mk 3 5 5) HighAtom355_2_keys .high) := []
theorem HighAtom355_2_mask : andMasks HighAtom355_2_keys.length (HighAtom355_2_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom355_2_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 3 5 5) [7,11,28]) :
    acceptKey (Counts.mk 3 5 5) (g.key (Counts.mk 3 5 5))=false :=
  high_candidate_atoms_cover (Counts.mk 3 5 5) [7,11,28] HighAtom355_2_keys HighAtom355_2_keys_eq HighAtom355_2_W HighAtom355_2_mask g hg
#print axioms HighAtom355_2_cover
theorem HighAtom355_cover (g : Graph) (hg:g∈highCanonicalPruned (Counts.mk 3 5 5)) :
  acceptKey (Counts.mk 3 5 5) (g.key (Counts.mk 3 5 5))=false := by
  rcases List.mem_flatMap.mp hg with ⟨A,hA,hg⟩
  change A∈canonHitRows 3 5 at hA
  rw [canonRows35] at hA
  simp at hA
  rcases hA with h|h|h
  · subst A
    exact HighAtom355_0_cover g hg
  · subst A
    exact HighAtom355_1_cover g hg
  · subst A
    exact HighAtom355_2_cover g hg
#print axioms HighAtom355_cover
def HighAtom445_0_keys : List Nat := []
theorem HighAtom445_0_keys_eq : (highAtAPruned (Counts.mk 4 4 5) [7,11,19,28]).map (Graph.key (Counts.mk 4 4 5))=HighAtom445_0_keys := by decide
def HighAtom445_0_W : List (CandidateAtomWitness (Counts.mk 4 4 5) HighAtom445_0_keys .high) := []
theorem HighAtom445_0_mask : andMasks HighAtom445_0_keys.length (HighAtom445_0_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom445_0_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 4 4 5) [7,11,19,28]) :
    acceptKey (Counts.mk 4 4 5) (g.key (Counts.mk 4 4 5))=false :=
  high_candidate_atoms_cover (Counts.mk 4 4 5) [7,11,19,28] HighAtom445_0_keys HighAtom445_0_keys_eq HighAtom445_0_W HighAtom445_0_mask g hg
#print axioms HighAtom445_0_cover
def HighAtom445_1_keys : List Nat := []
theorem HighAtom445_1_keys_eq : (highAtAPruned (Counts.mk 4 4 5) [7,11,21,25]).map (Graph.key (Counts.mk 4 4 5))=HighAtom445_1_keys := by decide
def HighAtom445_1_W : List (CandidateAtomWitness (Counts.mk 4 4 5) HighAtom445_1_keys .high) := []
theorem HighAtom445_1_mask : andMasks HighAtom445_1_keys.length (HighAtom445_1_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom445_1_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 4 4 5) [7,11,21,25]) :
    acceptKey (Counts.mk 4 4 5) (g.key (Counts.mk 4 4 5))=false :=
  high_candidate_atoms_cover (Counts.mk 4 4 5) [7,11,21,25] HighAtom445_1_keys HighAtom445_1_keys_eq HighAtom445_1_W HighAtom445_1_mask g hg
#print axioms HighAtom445_1_cover
def HighAtom445_2_keys : List Nat := []
theorem HighAtom445_2_keys_eq : (highAtAPruned (Counts.mk 4 4 5) [7,11,21,26]).map (Graph.key (Counts.mk 4 4 5))=HighAtom445_2_keys := by decide
def HighAtom445_2_W : List (CandidateAtomWitness (Counts.mk 4 4 5) HighAtom445_2_keys .high) := []
theorem HighAtom445_2_mask : andMasks HighAtom445_2_keys.length (HighAtom445_2_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom445_2_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 4 4 5) [7,11,21,26]) :
    acceptKey (Counts.mk 4 4 5) (g.key (Counts.mk 4 4 5))=false :=
  high_candidate_atoms_cover (Counts.mk 4 4 5) [7,11,21,26] HighAtom445_2_keys HighAtom445_2_keys_eq HighAtom445_2_W HighAtom445_2_mask g hg
#print axioms HighAtom445_2_cover
theorem HighAtom445_cover (g : Graph) (hg:g∈highCanonicalPruned (Counts.mk 4 4 5)) :
  acceptKey (Counts.mk 4 4 5) (g.key (Counts.mk 4 4 5))=false := by
  rcases List.mem_flatMap.mp hg with ⟨A,hA,hg⟩
  change A∈canonHitRows 4 5 at hA
  rw [canonRows45] at hA
  simp at hA
  rcases hA with h|h|h
  · subst A
    exact HighAtom445_0_cover g hg
  · subst A
    exact HighAtom445_1_cover g hg
  · subst A
    exact HighAtom445_2_cover g hg
#print axioms HighAtom445_cover
def HighAtom455_0_keys : List Nat := []
theorem HighAtom455_0_keys_eq : (highAtAPruned (Counts.mk 4 5 5) [7,11,19,28]).map (Graph.key (Counts.mk 4 5 5))=HighAtom455_0_keys := by decide
def HighAtom455_0_W : List (CandidateAtomWitness (Counts.mk 4 5 5) HighAtom455_0_keys .high) := []
theorem HighAtom455_0_mask : andMasks HighAtom455_0_keys.length (HighAtom455_0_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom455_0_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 4 5 5) [7,11,19,28]) :
    acceptKey (Counts.mk 4 5 5) (g.key (Counts.mk 4 5 5))=false :=
  high_candidate_atoms_cover (Counts.mk 4 5 5) [7,11,19,28] HighAtom455_0_keys HighAtom455_0_keys_eq HighAtom455_0_W HighAtom455_0_mask g hg
#print axioms HighAtom455_0_cover
def HighAtom455_1_keys : List Nat := []
theorem HighAtom455_1_keys_eq : (highAtAPruned (Counts.mk 4 5 5) [7,11,21,25]).map (Graph.key (Counts.mk 4 5 5))=HighAtom455_1_keys := by decide
def HighAtom455_1_W : List (CandidateAtomWitness (Counts.mk 4 5 5) HighAtom455_1_keys .high) := []
theorem HighAtom455_1_mask : andMasks HighAtom455_1_keys.length (HighAtom455_1_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom455_1_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 4 5 5) [7,11,21,25]) :
    acceptKey (Counts.mk 4 5 5) (g.key (Counts.mk 4 5 5))=false :=
  high_candidate_atoms_cover (Counts.mk 4 5 5) [7,11,21,25] HighAtom455_1_keys HighAtom455_1_keys_eq HighAtom455_1_W HighAtom455_1_mask g hg
#print axioms HighAtom455_1_cover
def HighAtom455_2_keys : List Nat := []
theorem HighAtom455_2_keys_eq : (highAtAPruned (Counts.mk 4 5 5) [7,11,21,26]).map (Graph.key (Counts.mk 4 5 5))=HighAtom455_2_keys := by decide
def HighAtom455_2_W : List (CandidateAtomWitness (Counts.mk 4 5 5) HighAtom455_2_keys .high) := []
theorem HighAtom455_2_mask : andMasks HighAtom455_2_keys.length (HighAtom455_2_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom455_2_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 4 5 5) [7,11,21,26]) :
    acceptKey (Counts.mk 4 5 5) (g.key (Counts.mk 4 5 5))=false :=
  high_candidate_atoms_cover (Counts.mk 4 5 5) [7,11,21,26] HighAtom455_2_keys HighAtom455_2_keys_eq HighAtom455_2_W HighAtom455_2_mask g hg
#print axioms HighAtom455_2_cover
theorem HighAtom455_cover (g : Graph) (hg:g∈highCanonicalPruned (Counts.mk 4 5 5)) :
  acceptKey (Counts.mk 4 5 5) (g.key (Counts.mk 4 5 5))=false := by
  rcases List.mem_flatMap.mp hg with ⟨A,hA,hg⟩
  change A∈canonHitRows 4 5 at hA
  rw [canonRows45] at hA
  simp at hA
  rcases hA with h|h|h
  · subst A
    exact HighAtom455_0_cover g hg
  · subst A
    exact HighAtom455_1_cover g hg
  · subst A
    exact HighAtom455_2_cover g hg
#print axioms HighAtom455_cover
def HighAtom555_0_keys : List Nat := []
theorem HighAtom555_0_keys_eq : (highAtAPruned (Counts.mk 5 5 5) [7,11,21,26,28]).map (Graph.key (Counts.mk 5 5 5))=HighAtom555_0_keys := by decide
def HighAtom555_0_W : List (CandidateAtomWitness (Counts.mk 5 5 5) HighAtom555_0_keys .high) := []
theorem HighAtom555_0_mask : andMasks HighAtom555_0_keys.length (HighAtom555_0_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighAtom555_0_cover (g : Graph) (hg:g∈highAtAPruned (Counts.mk 5 5 5) [7,11,21,26,28]) :
    acceptKey (Counts.mk 5 5 5) (g.key (Counts.mk 5 5 5))=false :=
  high_candidate_atoms_cover (Counts.mk 5 5 5) [7,11,21,26,28] HighAtom555_0_keys HighAtom555_0_keys_eq HighAtom555_0_W HighAtom555_0_mask g hg
#print axioms HighAtom555_0_cover
theorem HighAtom555_cover (g : Graph) (hg:g∈highCanonicalPruned (Counts.mk 5 5 5)) :
  acceptKey (Counts.mk 5 5 5) (g.key (Counts.mk 5 5 5))=false := by
  rcases List.mem_flatMap.mp hg with ⟨A,hA,hg⟩
  change A∈canonHitRows 5 5 at hA
  rw [canonRows55] at hA
  simp at hA
  subst A
  exact HighAtom555_0_cover g hg
#print axioms HighAtom555_cover
end M3Graph
