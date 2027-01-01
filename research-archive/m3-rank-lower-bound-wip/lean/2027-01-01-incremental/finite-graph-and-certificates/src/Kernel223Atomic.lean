import Slice223_0
import Atomic223_1
import Atomic223_3
import Atomic223_5
import Slice223_6
import Atomic223_7
import Atomic223_15
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
theorem cover223_normalized_atomic (g : Graph) (hb : g.bounded ns223=true)
    (hab : g.ab∈ab22) (ha : lowKey ns223 (g.key ns223)=true) :
    ∃ h∈old223, RelabelEquiv ns223 g h := by
  simp [ab22] at hab
  rcases hab with h|h|h|h|h|h|h
  · exact low_slice_cover ns223 old223 0 check223_0 g hb h ha
  · exact Atomic223_1_cover g hb h ha
  · exact Atomic223_3_cover g hb h ha
  · exact Atomic223_5_cover g hb h ha
  · exact low_slice_cover ns223 old223 6 check223_6 g hb h ha
  · exact Atomic223_7_cover g hb h ha
  · exact Atomic223_15_cover g hb h ha
theorem cover223_all_atomic (g : Graph) (hb : g.bounded ns223=true)
    (ha : ∀ h∈g.orbit ns223, lowKey ns223 (h.key ns223)=true) :
    ∃ h∈old223, RelabelEquiv ns223 g h :=
  lift_ab_cover ns223 g old223 ab22 hb (by decide) (by decide) (by decide)
    (fun h => lowKey ns223 (h.key ns223)=true) ha cover223_normalized_atomic
#print axioms cover223_normalized_atomic
#print axioms cover223_all_atomic
end M3Graph
