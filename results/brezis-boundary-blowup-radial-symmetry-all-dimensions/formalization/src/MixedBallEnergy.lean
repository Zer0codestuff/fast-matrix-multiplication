import MixedCutoffScale

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {μ : Measure V} [IsAddHaarMeasure μ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actual_mixed_ball_energy (u : V→ℝ) (F f : ℝ→ℝ)
    (v : OrthonormalBasis ι ℝ V) (x₀ : V) (r c ε η M K : ℝ)
    (hr : 0<r) (hc : 0<c) (hε : 0≤ε) (hη : 0<η) (hη1 : η≤1) (hM : 0<M)
    (hK : 0<K) (hKbound : ∀ x,cutoffDerivativeSum (ballTrim r x₀) v x≤K/r)
    (hbound : ∀ t,deriv Real.smoothTransition t≤M)
    (hsmall : ε/(2*c^2)≤1/2 ∧
      (Fintype.card ι:ℝ)^2*((Fintype.card ι:ℝ)+2)*(ε/(2*c^2))*(1+(Fintype.card ι:ℝ)*(8/3)*M)≤η/2)
    (hu : ∀ x∈closedBall x₀ r,ContDiffAt ℝ 2 u x ∧ (Δ u) x=f (u x))
    (hF : ContDiff ℝ 1 F) (hF' : ∀ t,HasDerivAt F (f t) t)
    (hFn : ∀ x∈closedBall x₀ r,0≤F (u x) ∧ F (u x)≤ε)
    (Z : ι→V→ℝ) (m : ι→ℝ) (hZ : ∀ i,ContDiff ℝ 1 (Z i))
    (hZs : ∀ i,HasCompactSupport (Z i))
    (hZe : ∀ x∈closedBall x₀ r,∀ i,Z i=ᶠ[𝓝 x] truncatedPseudoGradient c u F v i)
    (hm : 32*c≤Real.sqrt (Algebra.sq m)) :
    let EW := localMixedPositiveEnergy η c v Z m
    let DW := localMixedDisplacement η c Z m
    (∫ x in closedBall x₀ (r/2),EW x ∂μ)≤
      16*((Fintype.card ι:ℝ)^2*(16+144*(Fintype.card ι:ℝ)*M))^2*(K/r)^2*
        (∫ x in closedBall x₀ r,DW x ∂μ) := by
  let ξ := ballTrim r x₀
  let G := cutoffDerivativeSum ξ v
  let EW := localMixedPositiveEnergy η c v Z m
  let DW := localMixedDisplacement η c Z m
  let C := 16*((Fintype.card ι:ℝ)^2*(16+144*(Fintype.card ι:ℝ)*M))^2
  have hC : 0≤C := by dsimp [C]; positivity
  have hξ : ContDiff ℝ 1 ξ := (ballTrim_C2 r x₀).of_le (by norm_num)
  have hξs : HasCompactSupport ξ := ballTrim_compact r hr x₀
  have hξ0 : ∀ x∉closedBall x₀ r,ξ x=0 := fun x hx=>ballTrim_zero r hr x₀ x (le_of_lt (by simpa [mem_closedBall,dist_eq_norm,not_le] using hx))
  have hE := actual_local_mixed_energy (μ:=μ) (closedBall x₀ r) u F f v c ε η M hc hε hη hη1 hM hbound hsmall
    hu hF hF' hFn Z m hZ hZs hZe hm ξ hξ hξs hξ0
  change (∫ x,ξ x^2*EW x ∂μ)≤C*(∫ x,G x^2*DW x ∂μ) at hE
  have hEWc : Continuous EW := localMixedPositiveEnergy_continuous η c v Z m hZ
  have hDWc : Continuous DW := localMixedDisplacement_continuous η c Z m hZ
  have hEWn : ∀ x,0≤EW x := fun x=>mul_nonneg (hη.le.trans (meanWeight_range η _ _ hη hη1).1) (le_max_left _ _)
  have hDWn : ∀ x,0≤DW x := by
    intro x
    unfold DW localMixedDisplacement
    apply mul_nonneg (hη.le.trans (meanWeight_range η _ _ hη hη1).1)
    rw [meanDisplacementSq_eq]
    exact Algebra.sq_nonneg _
  have hEI : Integrable (fun x=>ξ x^2*EW x) μ :=
    ((hξ.continuous.pow 2).mul hEWc).integrable_of_hasCompactSupport
      (by simpa [pow_two] using (hξs.mul_right (f':=ξ)).mul_right)
  have hEinner : (∫ x in closedBall x₀ (r/2),EW x ∂μ)=
      ∫ x in closedBall x₀ (r/2),ξ x^2*EW x ∂μ := by
    apply setIntegral_congr_fun measurableSet_closedBall
    intro x hx
    have hh := ballTrim_one r hr x₀ x (by simpa [mem_closedBall,dist_eq_norm] using hx)
    change ξ x=1 at hh
    simp [hh]
  have hle : (∫ x in closedBall x₀ (r/2),EW x ∂μ)≤∫ x,ξ x^2*EW x ∂μ := by
    rw [hEinner]
    exact setIntegral_le_integral hEI (ae_of_all _ (fun x=>mul_nonneg (sq_nonneg _) (hEWn x)))
  have hG0 : ∀ x∉closedBall x₀ r,G x=0 := by
    intro x hx
    unfold G cutoffDerivativeSum ξ
    simp [ballTrim_fderiv_zero_outside r hr x₀ x _ hx]
  have hDouter : (∫ x,G x^2*DW x ∂μ)=∫ x in closedBall x₀ r,G x^2*DW x ∂μ := by
    rw [←integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x∈closedBall x₀ r
    · simp [hx]
    · simp [hx,hG0 x hx]
  have hGI : IntegrableOn (fun x=>G x^2*DW x) (closedBall x₀ r) μ :=
    (((cutoffDerivativeSum_continuous ξ v hξ).pow 2).mul hDWc).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hDWI : IntegrableOn DW (closedBall x₀ r) μ := hDWc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hD : (∫ x,G x^2*DW x ∂μ)≤(K/r)^2*(∫ x in closedBall x₀ r,DW x ∂μ) := by
    rw [hDouter,←integral_const_mul]
    apply setIntegral_mono_on hGI (hDWI.const_mul _) measurableSet_closedBall
    intro x hx
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (cutoffDerivativeSum_nonneg ξ v x) (by positivity)).mpr (hKbound x)) (hDWn x)
  change _≤C*(K/r)^2*_
  exact hle.trans (hE.trans (by nlinarith [mul_le_mul_of_nonneg_left hD hC]))

end Brezis
