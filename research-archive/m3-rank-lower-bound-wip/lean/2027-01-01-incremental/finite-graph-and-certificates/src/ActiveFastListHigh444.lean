import ActiveFastListHigh444_0
import ActiveHigh4441Split
import ActiveFastListHigh444_2
import ActiveFastListHigh444_3
import ActiveFastListHigh444_4
import ActiveFastListHigh444_5
import ActiveFastListHigh444_6
import ActiveFastListHigh444_7
import ActiveFastListHigh444_8
import ActiveFastListHigh444_9
import ActiveFastListHigh444_10
import ActiveFastListHigh444_11
import ActiveFastListHigh444_12
import ActiveFastListHigh444_13
import ActiveFastListHigh444_14
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
theorem HighWeak444_cover (g : Graph) (hg:g∈highCanonicalPruned (Counts.mk 4 4 4)) :
  acceptKey (Counts.mk 4 4 4) (g.key (Counts.mk 4 4 4))=false := by
  rcases List.mem_flatMap.mp hg with ⟨A,hA,hg⟩
  change A∈canonHitRows 4 4 at hA
  rw [canonRows44] at hA
  simp at hA
  rcases hA with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst A
    exact HighWeak444_0_cover g hg
  · subst A
    exact HighWeak444_1_cover g hg
  · subst A
    exact HighWeak444_2_cover g hg
  · subst A
    exact HighWeak444_3_cover g hg
  · subst A
    exact HighWeak444_4_cover g hg
  · subst A
    exact HighWeak444_5_cover g hg
  · subst A
    exact HighWeak444_6_cover g hg
  · subst A
    exact HighWeak444_7_cover g hg
  · subst A
    exact HighWeak444_8_cover g hg
  · subst A
    exact HighWeak444_9_cover g hg
  · subst A
    exact HighWeak444_10_cover g hg
  · subst A
    exact HighWeak444_11_cover g hg
  · subst A
    exact HighWeak444_12_cover g hg
  · subst A
    exact HighWeak444_13_cover g hg
  · subst A
    exact HighWeak444_14_cover g hg
#print axioms HighWeak444_cover
end M3Graph

