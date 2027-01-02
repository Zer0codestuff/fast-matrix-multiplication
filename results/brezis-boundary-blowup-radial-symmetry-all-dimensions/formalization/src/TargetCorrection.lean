import MeanTargetMap

open Filter Set Finset
open scoped Topology BigOperators
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The spatial pullback of the exact primitive correction, with cutoff
    expressed in squared target radius to avoid differentiating at zero. -/
noncomputable def targetCorrectionSwitch (c s : ℝ) : ℝ :=
  1-targetSwitch (4*c^2) (9*c^2) s

theorem targetCorrectionSwitch_contDiff (c : ℝ) :
    ContDiff ℝ 1 (targetCorrectionSwitch c) :=
  contDiff_const.sub (targetSwitch_contDiff (4*c^2) (9*c^2))

theorem targetCorrectionSwitch_low (c s : ℝ) (hc : 0<c) (hs : s≤4*c^2) :
    targetCorrectionSwitch c s=1 ∧ deriv (targetCorrectionSwitch c) s=0 := by
  have hab : 4*c^2<9*c^2 := by nlinarith
  constructor
  · simp [targetCorrectionSwitch,targetSwitch_zero _ _ _ hab hs]
  · have hm : IsLocalMax (targetCorrectionSwitch c) s := by
      filter_upwards with t
      unfold targetCorrectionSwitch
      rw [targetSwitch_zero _ _ _ hab hs]
      linarith [(targetSwitch_range (4*c^2) (9*c^2) t).1]
    exact hm.deriv_eq_zero

theorem targetCorrectionSwitch_high (c s : ℝ) (hc : 0<c) (hs : 9*c^2≤s) :
    targetCorrectionSwitch c s=0 ∧ deriv (targetCorrectionSwitch c) s=0 := by
  have hab : 4*c^2<9*c^2 := by nlinarith
  constructor
  · simp [targetCorrectionSwitch,targetSwitch_one _ _ _ hab hs]
  · have hm : IsLocalMin (targetCorrectionSwitch c) s := by
      filter_upwards with t
      unfold targetCorrectionSwitch
      rw [targetSwitch_one _ _ _ hab hs]
      linarith [(targetSwitch_range (4*c^2) (9*c^2) t).2]
    exact hm.deriv_eq_zero

noncomputable def targetRadiusSq (Z : ι → V → ℝ) :=
  meanDisplacementSq Z (fun _ => 0)

noncomputable def targetCorrectionMap (c : ℝ) (Z : ι → V → ℝ) (m : ι → ℝ)
    (i j : ι) (x : V) : ℝ :=
  targetCorrectionSwitch c (targetRadiusSq Z x)*(m i*Z j x-m j*Z i x)

theorem targetCorrectionMap_contDiff (c : ℝ) (Z : ι → V → ℝ) (m : ι → ℝ)
    (i j : ι) (hZ : ∀ i, ContDiff ℝ 1 (Z i)) :
    ContDiff ℝ 1 (targetCorrectionMap c Z m i j) :=
  ((targetCorrectionSwitch_contDiff c).comp (meanDisplacementSq_contDiff Z _ hZ)).mul
    ((contDiff_const.mul (hZ j)).sub (contDiff_const.mul (hZ i)))

theorem targetCorrectionMap_fderiv (c : ℝ) (Z : ι → V → ℝ) (m : ι → ℝ)
    (i j : ι) (x a : V) (hZ : ∀ i, ContDiff ℝ 1 (Z i)) :
    fderiv ℝ (targetCorrectionMap c Z m i j) x a=
    targetCorrectionSwitch c (targetRadiusSq Z x)*(m i*fderiv ℝ (Z j) x a-m j*fderiv ℝ (Z i) x a)+
      deriv (targetCorrectionSwitch c) (targetRadiusSq Z x)*
      (2*∑ k,Z k x*fderiv ℝ (Z k) x a)*(m i*Z j x-m j*Z i x) := by
  let s := targetRadiusSq Z
  let χ := targetCorrectionSwitch c
  let H : V → ℝ := fun x => m i*Z j x-m j*Z i x
  have hs : DifferentiableAt ℝ s x :=
    (meanDisplacementSq_contDiff Z _ hZ).differentiable (by norm_num) x
  have hp := ((targetCorrectionSwitch_contDiff c).differentiable (by norm_num) (s x)).hasDerivAt.comp_hasFDerivAt x hs.hasFDerivAt
  have hH : HasFDerivAt H (m i • fderiv ℝ (Z j) x-m j • fderiv ℝ (Z i) x) x := by
    have hh := (((hZ j).differentiable (by norm_num) x).hasFDerivAt.const_smul (m i)).sub
      (((hZ i).differentiable (by norm_num) x).hasFDerivAt.const_smul (m j))
    exact hh
  have hh := hp.mul hH
  have hF : fderiv ℝ (targetCorrectionMap c Z m i j) x =
    χ (s x) • (m i • fderiv ℝ (Z j) x-m j • fderiv ℝ (Z i) x)+
      H x • (deriv χ (s x) • fderiv ℝ s x) := hh.fderiv
  rw [hF]
  change χ (s x)*(m i*fderiv ℝ (Z j) x a-m j*fderiv ℝ (Z i) x a)+
    H x*(deriv χ (s x)*fderiv ℝ s x a)=_
  have hDs : fderiv ℝ s x a=2*(∑ k,Z k x*fderiv ℝ (Z k) x a) := by
    simpa [s,targetRadiusSq] using meanDisplacementSq_fderiv Z (fun _ => 0) x a hZ
  rw [hDs]
  dsimp [χ,s,H]
  ring

/-- At low target radius (including the endpoint), exact correction eliminates
    the constant mean term and leaves the radial-cancelling antisymmetric
    form with coefficient equal to the true pseudo-gradient. -/
theorem correctedForm_low_exact (η τ c : ℝ) (Z : ι → V → ℝ) (m : ι → ℝ)
    (i j : ι) (x a : V) (hτ : 0<τ) (hc : 0<c)
    (hZ : ∀ i, ContDiff ℝ 1 (Z i))
    (hlo : targetRadiusSq Z x≤4*c^2) (hfar : τ^2≤meanDisplacementSq Z m x) :
    correctedForm (meanTargetMap η τ Z m) Z (targetCorrectionMap c Z m) i j x a=
      Z i x*fderiv ℝ (Z j) x a-Z j x*fderiv ℝ (Z i) x a := by
  unfold correctedForm meanTargetMap
  rw [targetCorrectionMap_fderiv c Z m i j x a hZ,meanWeight_high η τ _ hτ hfar,
    (targetCorrectionSwitch_low c _ hc hlo).1,(targetCorrectionSwitch_low c _ hc hlo).2]
  ring

theorem correctedForm_high_exact (η τ c : ℝ) (Z : ι → V → ℝ) (m : ι → ℝ)
    (i j : ι) (x a : V) (hc : 0<c) (hZ : ∀ i, ContDiff ℝ 1 (Z i))
    (hhi : 9*c^2≤targetRadiusSq Z x) :
    correctedForm (meanTargetMap η τ Z m) Z (targetCorrectionMap c Z m) i j x a=
      meanWeight η τ (meanDisplacementSq Z m x)*
        ((Z i x-m i)*fderiv ℝ (Z j) x a-(Z j x-m j)*fderiv ℝ (Z i) x a) := by
  unfold correctedForm meanTargetMap
  rw [targetCorrectionMap_fderiv c Z m i j x a hZ,
    (targetCorrectionSwitch_high c _ hc hhi).1,(targetCorrectionSwitch_high c _ hc hhi).2]
  ring

end Brezis
