import PrimitiveSort
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
theorem canonRows24 : canonHitRows 2 4 = [[3, 5], [3, 7], [3, 12], [3, 13], [7, 7], [7, 11]] := by
  rw [canonHitRows_eq_fast] <;> decide
theorem canonRows34 : canonHitRows 3 4 = [[3, 5, 9], [3, 5, 10], [3, 5, 11], [3, 5, 14], [3, 7, 11], [3, 7, 12], [3, 7, 13], [3, 13, 13], [3, 13, 14], [7, 7, 11], [7, 11, 13]] := by
  rw [canonHitRows_eq_fast] <;> decide
theorem canonRows44 : canonHitRows 4 4 = [[3, 5, 9, 14], [3, 5, 10, 12], [3, 5, 10, 13], [3, 5, 11, 13], [3, 5, 11, 14], [3, 5, 14, 14], [3, 7, 11, 12], [3, 7, 11, 13], [3, 7, 12, 13], [3, 7, 13, 13], [3, 7, 13, 14], [3, 13, 13, 14], [7, 7, 11, 11], [7, 7, 11, 13], [7, 11, 13, 14]] := by
  rw [canonHitRows_eq_fast] <;> decide
theorem canonRows25 : canonHitRows 2 5 = [[7, 11], [7, 25]] := by
  rw [canonHitRows_eq_fast] <;> decide
theorem canonRows35 : canonHitRows 3 5 = [[7, 11, 19], [7, 11, 21], [7, 11, 28]] := by
  rw [canonHitRows_eq_fast] <;> decide
theorem canonRows45 : canonHitRows 4 5 = [[7, 11, 19, 28], [7, 11, 21, 25], [7, 11, 21, 26]] := by
  rw [canonHitRows_eq_fast] <;> decide
theorem canonRows55 : canonHitRows 5 5 = [[7, 11, 21, 26, 28]] := by
  rw [canonHitRows_eq_fast] <;> decide
end M3Graph
