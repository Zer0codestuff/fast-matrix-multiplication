import Profiles
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
theorem check223_6 : sliceLowCheck ns223 old223 6 := by
  unfold sliceLowCheck
  decide
#print axioms check223_6
end M3Graph
