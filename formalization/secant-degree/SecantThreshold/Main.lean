import SecantThreshold.Phase
import SecantThreshold.Gradient

namespace SecantThreshold

/-- Fixed linear rank threshold, with the type and limit interface explicit. -/
theorem fixed_linear_rank_threshold (H : SpectralDeFinettiLimit) :
    LinearThreshold ∧ Superlinear ∧ (∀ c : ℝ, 0 < c → c < 2 → LinearDegrees c) :=
  let ht := double_limit H.potential
  ⟨ht,above_two ht,below_two⟩

end SecantThreshold
