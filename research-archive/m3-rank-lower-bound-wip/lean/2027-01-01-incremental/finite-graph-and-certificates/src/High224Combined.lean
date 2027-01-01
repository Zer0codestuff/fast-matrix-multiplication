import HighMemo224_0
import HighAtom224_1
import HighWeak224_2
import HighWeak224_3
import HighAtom224_4
import HighAtom224_5
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
theorem HighAtom224_cover (g : Graph) (hg:g∈highCanonicalPruned (Counts.mk 2 2 4)) :
  acceptKey (Counts.mk 2 2 4) (g.key (Counts.mk 2 2 4))=false := by
  rcases List.mem_flatMap.mp hg with ⟨A,hA,hg⟩
  change A∈canonHitRows 2 4 at hA
  rw [canonRows24] at hA
  simp at hA
  rcases hA with h|h|h|h|h|h
  · subst A
    exact HighMemo224_0_cover g hg
  · subst A
    exact HighAtom224_1_cover g hg
  · subst A
    exact HighWeak224_2_cover g hg
  · subst A
    exact HighWeak224_3_cover g hg
  · subst A
    exact HighAtom224_4_cover g hg
  · subst A
    exact HighAtom224_5_cover g hg
#print axioms HighAtom224_cover
end M3Graph

