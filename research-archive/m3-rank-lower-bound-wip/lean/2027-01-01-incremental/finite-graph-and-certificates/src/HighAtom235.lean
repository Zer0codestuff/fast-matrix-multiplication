import HighAtom235_0
import HighAtom235_1
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
theorem HighAtom235_cover (g : Graph) (hg:g∈highCanonicalPruned (Counts.mk 2 3 5)) :
  acceptKey (Counts.mk 2 3 5) (g.key (Counts.mk 2 3 5))=false := by
  rcases List.mem_flatMap.mp hg with ⟨A,hA,hg⟩
  change A∈canonHitRows 2 5 at hA
  rw [canonRows25] at hA
  simp at hA
  rcases hA with h|h
  · subst A
    exact HighAtom235_0_cover g hg
  · subst A
    exact HighAtom235_1_cover g hg
#print axioms HighAtom235_cover
end M3Graph

