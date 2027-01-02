import RadialSpeedRatio

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators Interval
namespace Brezis.RadialEnergy

/-- Smooth absolute-value majorant for the damped first component of the
    true coupled inverse radial ODE. No integrating-factor premise needed. -/
theorem damped_abs_integral (w ρ a b : ℝ→ℝ) (T t : ℝ) (ht : T≤t)
    (hbc : ContinuousOn b (Icc T t))
    (hρc : ContinuousOn ρ (Icc T t))
    (hpos : ∀ s∈Icc T t,0≤a s ∧ 0≤b s)
    (hw : ∀ s∈Icc T t,HasDerivAt w (-a s*w s+b s*ρ s) s) :
    |w t|≤Real.sqrt ((w T)^2+1)+∫ s in T..t,b s*|ρ s| := by
  let V := fun s=>Real.sqrt ((w s)^2+1)
  have hVp : ∀ s,0<V s := fun s=>Real.sqrt_pos.mpr (by positivity)
  have hVw : ∀ s,|w s|≤V s := by
    intro s
    apply (sq_le_sq₀ (abs_nonneg _) (hVp s).le).mp
    rw [sq_abs,show (V s)^2=(w s)^2+1 from Real.sq_sqrt (by positivity)]
    linarith
  have hVd : ∀ s∈Icc T t,HasDerivAt V
    (w s*(-a s*w s+b s*ρ s)/V s) s := by
    intro s hs
    have hh := (((hw s hs).pow 2).add_const 1).sqrt (by positivity : (w s)^2+1≠0)
    convert hh using 1
    norm_num
    change _ = _ / (2*V s)
    field_simp [(hVp s).ne']
  have hVbound : ∀ s∈Icc T t,w s*(-a s*w s+b s*ρ s)/V s≤b s*|ρ s| := by
    intro s hs
    obtain ⟨ha,hb⟩ := hpos s hs
    apply (div_le_iff₀ (hVp s)).mpr
    have hh : w s*ρ s≤|w s| * |ρ s| := by rw [←abs_mul]; exact le_abs_self _
    have h1 := mul_le_mul_of_nonneg_left hh hb
    have h2 := mul_le_mul_of_nonneg_right (hVw s) (abs_nonneg (ρ s))
    have h3 := mul_le_mul_of_nonneg_left h2 hb
    nlinarith [mul_nonneg ha (sq_nonneg (w s))]
  let G := fun s=>b s*|ρ s|
  let J := fun s=>∫ x in T..s,G x
  have hGc : ContinuousOn G (Icc T t) := hbc.mul hρc.abs
  have hGi : IntegrableOn G (Icc T t) volume := hGc.integrableOn_Icc
  have hJc : ContinuousOn J (Icc T t) := by
    have hi : IntegrableOn G (uIcc T t) volume := by rwa [uIcc_of_le ht]
    simpa only [J,uIcc_of_le ht] using intervalIntegral.continuousOn_primitive_interval hi
  have hJd : ∀ s∈Ioo T t,HasDerivAt J (G s) s := by
    intro s hs
    have hi := (hGc.mono (Icc_subset_Icc le_rfl hs.2.le)).intervalIntegrable_of_Icc (μ:=volume) hs.1.le
    have hsm := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
      (hGc.aestronglyMeasurable (μ:=volume) measurableSet_Icc) (Icc_mem_nhds hs.1 hs.2)
    exact intervalIntegral.integral_hasDerivAt_right hi hsm
      ((hGc s (Ioo_subset_Icc_self hs)).continuousAt (Icc_mem_nhds hs.1 hs.2))
  have hVc : ContinuousOn V (Icc T t) := fun s hs=>(hVd s hs).continuousAt.continuousWithinAt
  have hA : AntitoneOn (fun s=>V s-J s) (Icc T t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc T t)
      (hVc.sub hJc)
    · intro s hs
      rw [interior_Icc] at hs
      exact ((hVd s (Ioo_subset_Icc_self hs)).sub (hJd s hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hh := ((hVd s (Ioo_subset_Icc_self hs)).sub (hJd s hs)).deriv
      change deriv (V-J) s≤0
      rw [hh]
      exact sub_nonpos.mpr (hVbound s (Ioo_subset_Icc_self hs))
  have h1 := hA (show T∈Icc T t from ⟨le_rfl,ht⟩) (show t∈Icc T t from ⟨ht,le_rfl⟩) ht
  have hJT : J T=0 := by simp [J]
  change V t-J t≤V T-J T at h1
  rw [hJT] at h1
  exact (hVw t).trans (by change V t≤V T+J t; linarith)

end Brezis.RadialEnergy
