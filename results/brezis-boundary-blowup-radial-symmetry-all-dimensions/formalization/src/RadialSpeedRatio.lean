import RadialSpeedAsymptotic

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

theorem positive_speed_deficit_ratio (F p g ε : ℝ)
    (hF : 0<F) (hp : 0<p) (hε : 0≤ε)
    (he : g=F-p^2/2) (hg : |g|≤ε*F) :
    |p/Real.sqrt (2*F)-1|≤ε := by
  let q := p/Real.sqrt (2*F)
  have hq : 0≤q := div_nonneg hp.le (Real.sqrt_nonneg _)
  have hs : 0<Real.sqrt (2*F) := Real.sqrt_pos.mpr (by positivity)
  have hq2 : q^2=1-g/F := by
    dsimp [q]
    rw [div_pow,Real.sq_sqrt (by positivity : 0≤2*F)]
    rw [he]
    field_simp [hF.ne']
    ring
  have hh : |q^2-1|≤ε := by
    rw [hq2,show 1-g/F-1= -(g/F) by ring,abs_neg,abs_div,abs_of_pos hF]
    exact (div_le_iff₀ hF).mpr hg
  have hfact : |q^2-1|=|q-1| *(q+1) := by
    rw [show q^2-1=(q-1)*(q+1) by ring,abs_mul,abs_of_nonneg (by linarith : 0≤q+1)]
  rw [hfact] at hh
  have hle : |q-1|≤|q-1| *(q+1) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  exact hle.trans hh

theorem inverse_speed_ratio (F p g : ℝ→ℝ) (S : ℝ)
    (h : ∀ s≥S,0<F s ∧ 0<p s ∧ g s=F s-(p s)^2/2)
    (hsmall : ∀ ε>0,∀ᶠ s in atTop,|g s|≤ε*F s) :
    Tendsto (fun s=>p s/Real.sqrt (2*F s)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop S,hsmall (ε/2) (by positivity)] with s hs hg
  have hh := h s hs
  rw [Real.dist_eq]
  exact (positive_speed_deficit_ratio (F s) (p s) (g s) (ε/2) hh.1 hh.2.1
    (by positivity) hh.2.2 hg).trans_lt (by linarith)

theorem speed_comparable_from_deficit (F p g : ℝ) (hF : 0<F) (hp : 0<p)
    (he : g=F-p^2/2) (hg : |g|≤F/2) :
    Real.sqrt F≤p ∧ p≤2*Real.sqrt F := by
  have hh := abs_le.mp hg
  constructor
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) hp.le).mp
    rw [Real.sq_sqrt hF.le]
    linarith
  · apply (sq_le_sq₀ hp.le (by positivity)).mp
    nlinarith [Real.sq_sqrt hF.le]

end Brezis.RadialEnergy
