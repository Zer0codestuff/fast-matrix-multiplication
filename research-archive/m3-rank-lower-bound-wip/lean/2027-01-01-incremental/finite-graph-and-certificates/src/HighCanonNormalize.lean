import HighCanonLists
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
theorem canonRows24_cover : hitCanonCheck 2 4=true := by
  unfold hitCanonCheck
  rw [canonRows24]
  simp only [permRows_eq_fast] <;> decide
#print axioms canonRows24_cover
theorem canonRows34_cover : hitCanonCheck 3 4=true := by
  unfold hitCanonCheck
  rw [canonRows34]
  simp only [permRows_eq_fast] <;> decide
#print axioms canonRows34_cover
theorem canonRows44_cover : hitCanonCheck 4 4=true := by
  unfold hitCanonCheck
  rw [canonRows44]
  simp only [permRows_eq_fast] <;> decide
#print axioms canonRows44_cover
theorem canonRows25_cover : hitCanonCheck 2 5=true := by
  unfold hitCanonCheck
  rw [canonRows25]
  simp only [permRows_eq_fast] <;> decide
#print axioms canonRows25_cover
theorem canonRows35_cover : hitCanonCheck 3 5=true := by
  unfold hitCanonCheck
  rw [canonRows35]
  simp only [permRows_eq_fast] <;> decide
#print axioms canonRows35_cover
theorem canonRows45_cover : hitCanonCheck 4 5=true := by
  unfold hitCanonCheck
  rw [canonRows45]
  simp only [permRows_eq_fast] <;> decide
#print axioms canonRows45_cover
theorem canonRows55_cover : hitCanonCheck 5 5=true := by
  unfold hitCanonCheck
  rw [canonRows55]
  simp only [permRows_eq_fast] <;> decide
#print axioms canonRows55_cover
end M3Graph
