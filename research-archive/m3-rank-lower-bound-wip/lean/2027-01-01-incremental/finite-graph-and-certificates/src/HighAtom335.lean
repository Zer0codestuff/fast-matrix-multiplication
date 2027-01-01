import HighAtom335_0
import HighAtom335_1
import HighAtom335_2
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
theorem HighAtom335_cover (g : Graph) (hg:g∈highCanonicalPruned (Counts.mk 3 3 5)) :
  acceptKey (Counts.mk 3 3 5) (g.key (Counts.mk 3 3 5))=false := by
  rcases List.mem_flatMap.mp hg with ⟨A,hA,hg⟩
  change A∈canonHitRows 3 5 at hA
  rw [canonRows35] at hA
  simp at hA
  rcases hA with h|h|h
  · subst A
    exact HighAtom335_0_cover g hg
  · subst A
    exact HighAtom335_1_cover g hg
  · subst A
    exact HighAtom335_2_cover g hg
#print axioms HighAtom335_cover
end M3Graph

