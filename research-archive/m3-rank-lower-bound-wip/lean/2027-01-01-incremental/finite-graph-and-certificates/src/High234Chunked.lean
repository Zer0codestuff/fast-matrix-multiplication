import HighChunk234_0
import HighChunk234_1
import HighChunk234_2
import HighChunk234_3
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
theorem HighAtom234_cover (g : Graph) (hg:g∈highCanonicalPruned (Counts.mk 2 3 4)) :
  acceptKey (Counts.mk 2 3 4) (g.key (Counts.mk 2 3 4))=false := by
  rcases List.mem_flatMap.mp hg with ⟨A,hA,hg⟩
  change A∈canonHitRows 2 4 at hA
  rw [canonRows24] at hA
  simp at hA
  rcases hA with h|h|h|h|h|h
  · subst A
    exact HighWeak234_0_cover g hg
  · subst A
    exact HighWeak234_1_cover g hg
  · subst A
    exact HighWeak234_2_cover g hg
  · subst A
    exact HighWeak234_3_cover g hg
  · subst A
    exact HighWeak234_4_cover g hg
  · subst A
    exact HighWeak234_5_cover g hg
#print axioms HighAtom234_cover
end M3Graph

