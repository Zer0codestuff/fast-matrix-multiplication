import HighChunk244_0
import HighChunk244_1
import HighChunk244_2
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
theorem HighAtom244_cover (g : Graph) (hg:g∈highCanonicalPruned (Counts.mk 2 4 4)) :
  acceptKey (Counts.mk 2 4 4) (g.key (Counts.mk 2 4 4))=false := by
  rcases List.mem_flatMap.mp hg with ⟨A,hA,hg⟩
  change A∈canonHitRows 2 4 at hA
  rw [canonRows24] at hA
  simp at hA
  rcases hA with h|h|h|h|h|h
  · subst A
    exact HighWeak244_0_cover g hg
  · subst A
    exact HighWeak244_1_cover g hg
  · subst A
    exact HighWeak244_2_cover g hg
  · subst A
    exact HighWeak244_3_cover g hg
  · subst A
    exact HighWeak244_4_cover g hg
  · subst A
    exact HighWeak244_5_cover g hg
#print axioms HighAtom244_cover
end M3Graph

