import Atomic233_0Combined
import Atomic233_1Combined
import Atomic233_3Combined
import Atomic233_7Combined
import Atomic233_9Combined
import Atomic233_10Combined
import Atomic233_11Combined
import Atomic233_14Combined
import Atomic233_15Combined
import Atomic233_27Combined
import Atomic233_29Combined
import Atomic233_31Combined
import Atomic233_63Combined
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
theorem cover233_normalized_atomic (g : Graph) (hb : g.bounded ns233=true)
    (hab : g.ab∈ab23) (ha : lowKey ns233 (g.key ns233)=true) :
    ∃ h∈old233, RelabelEquiv ns233 g h := by
  simp [ab23] at hab
  rcases hab with h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact Atomic233_0_cover g hb h ha
  · exact Atomic233_1_cover g hb h ha
  · exact Atomic233_3_cover g hb h ha
  · exact Atomic233_7_cover g hb h ha
  · exact Atomic233_9_cover g hb h ha
  · exact Atomic233_10_cover g hb h ha
  · exact Atomic233_11_cover g hb h ha
  · exact Atomic233_14_cover g hb h ha
  · exact Atomic233_15_cover g hb h ha
  · exact Atomic233_27_cover g hb h ha
  · exact Atomic233_29_cover g hb h ha
  · exact Atomic233_31_cover g hb h ha
  · exact Atomic233_63_cover g hb h ha
theorem cover233_all_atomic (g : Graph) (hb : g.bounded ns233=true)
    (ha : ∀ h∈g.orbit ns233, lowKey ns233 (h.key ns233)=true) :
    ∃ h∈old233, RelabelEquiv ns233 g h :=
  lift_ab_cover ns233 g old233 ab23 hb (by decide) (by decide) (by decide)
    (fun h => lowKey ns233 (h.key ns233)=true) ha cover233_normalized_atomic
#print axioms cover233_normalized_atomic
#print axioms cover233_all_atomic
end M3Graph
