import HighAtom345_0
import HighAtom345_1
import HighAtom345_2
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
theorem HighAtom345_cover (g : Graph) (hg:g∈highCanonicalPruned (Counts.mk 3 4 5)) :
  acceptKey (Counts.mk 3 4 5) (g.key (Counts.mk 3 4 5))=false := by
  rcases List.mem_flatMap.mp hg with ⟨A,hA,hg⟩
  change A∈canonHitRows 3 5 at hA
  rw [canonRows35] at hA
  simp at hA
  rcases hA with h|h|h
  · subst A
    exact HighAtom345_0_cover g hg
  · subst A
    exact HighAtom345_1_cover g hg
  · subst A
    exact HighAtom345_2_cover g hg
#print axioms HighAtom345_cover
end M3Graph

