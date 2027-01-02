import PseudoJet

open Filter Set Finset
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def pressure (u F : V → ℝ) (v : ι → V) (x : V) : ℝ :=
  speedSq (gradientCoordinate u v) x-2*F x

/-- Here the primitive is evaluated on the actual solution. -/
noncomputable def solPressure (u : V → ℝ) (F : ℝ → ℝ) (v : ι → V) (x : V) : ℝ :=
  pressure u (F ∘ u) v x

noncomputable def pseudoModulus (u : V → ℝ) (F : ℝ → ℝ) (v : ι → V) (x : V) : ℝ :=
  Real.sqrt (solPressure u F v x)

noncomputable def truncatedPseudoGradient (c : ℝ) (u : V → ℝ) (F : ℝ → ℝ)
    (v : ι → V) (i : ι) (x : V) : ℝ :=
  targetTrunc c (pseudoModulus u F v x)*unitDirection (gradientCoordinate u v) i x

theorem solPressure_contDiffAt (u : V → ℝ) (F : ℝ → ℝ) (v : ι → V) (x : V)
    (hu : ContDiffAt ℝ 2 u x) (hF : ContDiffAt ℝ 1 F (u x)) :
    ContDiffAt ℝ 1 (solPressure u F v) x := by
  exact (speedSq_contDiffAt (gradientCoordinate u v) x
    (fun i => gradientCoordinate_contDiffAt u v i x hu)).sub
    ((hF.comp x (hu.of_le (by norm_num))).const_smul (2:ℝ))

theorem pseudoModulus_continuousAt (u : V → ℝ) (F : ℝ → ℝ) (v : ι → V) (x : V)
    (hu : ContDiffAt ℝ 2 u x) (hF : ContDiffAt ℝ 1 F (u x)) :
    ContinuousAt (pseudoModulus u F v) x :=
  Real.continuous_sqrt.continuousAt.comp (solPressure_contDiffAt u F v x hu hF).continuousAt

theorem pseudoModulus_pos_speed (u : V → ℝ) (F : ℝ → ℝ) (v : ι → V) (x : V)
    (hF : 0≤F (u x)) (ha : 0<pseudoModulus u F v x) :
    0<speed (gradientCoordinate u v) x ∧
      pseudoModulus u F v x≤speed (gradientCoordinate u v) x := by
  have hp : 0<solPressure u F v x := Real.sqrt_pos.mp ha
  have hh : solPressure u F v x≤speedSq (gradientCoordinate u v) x := by
    unfold solPressure pressure
    simp [Function.comp_def,hF]
  exact ⟨Real.sqrt_pos.mpr (hp.trans_le hh), Real.sqrt_le_sqrt hh⟩

theorem pseudoModulus_contDiffAt (u : V → ℝ) (F : ℝ → ℝ) (v : ι → V) (x : V)
    (hu : ContDiffAt ℝ 2 u x) (hF : ContDiffAt ℝ 1 F (u x))
    (ha : 0<pseudoModulus u F v x) :
    ContDiffAt ℝ 1 (pseudoModulus u F v) x :=
  (solPressure_contDiffAt u F v x hu hF).sqrt (Real.sqrt_pos.mp ha).ne'

/-- The actual pressure derivative, as in the original analytic proof. -/
theorem solPressure_fderiv (u : V → ℝ) (F : ℝ → ℝ) (v : ι → V) (x a : V) (f : ℝ)
    (hu : ContDiffAt ℝ 2 u x) (hF : HasDerivAt F f (u x))
    (hq : 0<speed (gradientCoordinate u v) x) :
    fderiv ℝ (solPressure u F v) x a=
    2*speed (gradientCoordinate u v) x*fderiv ℝ (speed (gradientCoordinate u v)) x a-
      2*f*fderiv ℝ u x a := by
  let U := gradientCoordinate u v
  have hU : ∀ i, ContDiffAt ℝ 1 (U i) x := fun i=>gradientCoordinate_contDiffAt u v i x hu
  have h1 := (speedSq_contDiffAt U x hU).differentiableAt (by norm_num) |>.hasFDerivAt
  have h2 := (hF.comp_hasFDerivAt x (hu.differentiableAt (by norm_num)).hasFDerivAt).const_smul (2:ℝ)
  have he : fderiv ℝ (solPressure u F v) x =
    fderiv ℝ (speedSq U) x-(2:ℝ) • (f • fderiv ℝ u x) := (h1.sub h2).fderiv
  rw [he]
  change fderiv ℝ (speedSq U) x a-2*(f*fderiv ℝ u x a)=
    2*speed U x*fderiv ℝ (speed U) x a-2*f*fderiv ℝ u x a
  rw [speedSq_fderiv U x a hU,speed_fderiv U x a hU hq]
  have hq' : speed U x≠0 := hq.ne'
  field_simp [hq']

/-- Actual pseudo-modulus gradient identity c_i=q/a*(b_i-f n_i). -/
theorem pseudoModulus_fderiv_basis (u : V → ℝ) (F : ℝ → ℝ) (v : ι → V) (x : V)
    (f : ℝ) (hu : ContDiffAt ℝ 2 u x) (hF : ContDiffAt ℝ 1 F (u x))
    (hF' : HasDerivAt F f (u x)) (hFnonneg : 0≤F (u x))
    (ha : 0<pseudoModulus u F v x) (i : ι) :
    fderiv ℝ (pseudoModulus u F v) x (v i)=
      speed (gradientCoordinate u v) x/pseudoModulus u F v x*
        (fderiv ℝ (speed (gradientCoordinate u v)) x (v i)-
          f*unitDirection (gradientCoordinate u v) i x) := by
  let U := gradientCoordinate u v
  let q := speed U x
  let a := pseudoModulus u F v x
  have hq : 0<q := (pseudoModulus_pos_speed u F v x hFnonneg ha).1
  have hh := ((solPressure_contDiffAt u F v x hu hF).differentiableAt (by norm_num)).hasFDerivAt.sqrt
    (Real.sqrt_pos.mp ha).ne'
  have he : fderiv ℝ (pseudoModulus u F v) x=(1/(2*a)) • fderiv ℝ (solPressure u F v) x := hh.fderiv
  rw [he]
  change (1/(2*a))*fderiv ℝ (solPressure u F v) x (v i)=
    q/a*(fderiv ℝ (speed U) x (v i)-f*(U i x/q))
  rw [solPressure_fderiv u F v x (v i) f hu hF' hq]
  change (1/(2*a))*(2*q*fderiv ℝ (speed U) x (v i)-2*f*U i x)=_
  field_simp [hq.ne',ha.ne']

/-- Away from the zero pseudo-modulus, the cutoff is differentiable and
    its derivative is exactly the radial-jet expression. -/
theorem truncatedPseudoGradient_fderiv (c : ℝ) (u : V → ℝ) (F : ℝ → ℝ) (v : ι → V)
    (x b : V) (i : ι) (hu : ContDiffAt ℝ 2 u x) (hF : ContDiffAt ℝ 1 F (u x))
    (hFnonneg : 0≤F (u x)) (ha : 0<pseudoModulus u F v x) :
    fderiv ℝ (truncatedPseudoGradient c u F v i) x b=
      unitDirection (gradientCoordinate u v) i x*
        (deriv (targetTrunc c) (pseudoModulus u F v x)*fderiv ℝ (pseudoModulus u F v) x b)+
      targetTrunc c (pseudoModulus u F v x)*
        fderiv ℝ (unitDirection (gradientCoordinate u v) i) x b := by
  let U := gradientCoordinate u v
  have hU : ∀ i, ContDiffAt ℝ 1 (U i) x := fun i=>gradientCoordinate_contDiffAt u v i x hu
  have hq := (pseudoModulus_pos_speed u F v x hFnonneg ha).1
  have h1 := ((targetTrunc_contDiff c).differentiable (by norm_num) (pseudoModulus u F v x)).hasDerivAt.comp_hasFDerivAt x
    ((pseudoModulus_contDiffAt u F v x hu hF ha).differentiableAt (by norm_num)).hasFDerivAt
  have h2 := ((direction_contDiffAt U i x hU hq).differentiableAt (by norm_num)).hasFDerivAt
  have hh := h1.mul h2
  have he : fderiv ℝ (truncatedPseudoGradient c u F v i) x =
    targetTrunc c (pseudoModulus u F v x) • fderiv ℝ (unitDirection U i) x+
      unitDirection U i x • deriv (targetTrunc c) (pseudoModulus u F v x) • fderiv ℝ (pseudoModulus u F v) x := hh.fderiv
  rw [he]
  change targetTrunc c (pseudoModulus u F v x)*fderiv ℝ (unitDirection U i) x b+
      unitDirection U i x*(deriv (targetTrunc c) (pseudoModulus u F v x)*fderiv ℝ (pseudoModulus u F v) x b)=_
  ring

/-- The cutoff pseudo-gradient is genuinely C1 even at zero pressure:
    on a<c it is locally zero, and at a≥c>0 all scalar square roots and
    quotients are locally smooth. -/
theorem truncatedPseudoGradient_contDiffAt (c : ℝ) (u : V → ℝ) (F : ℝ → ℝ) (v : ι → V)
    (x : V) (i : ι) (hc : 0<c) (hu : ContDiffAt ℝ 2 u x)
    (hF : ContDiffAt ℝ 1 F (u x)) (hFnonneg : 0≤F (u x)) :
    ContDiffAt ℝ 1 (truncatedPseudoGradient c u F v i) x := by
  by_cases ha : pseudoModulus u F v x<c
  · have he : truncatedPseudoGradient c u F v i =ᶠ[𝓝 x] fun _=>0 := by
      filter_upwards [(pseudoModulus_continuousAt u F v x hu hF).eventually (Iio_mem_nhds ha)] with y hy
      simp [truncatedPseudoGradient,targetTrunc_zero c _ hc hy.le]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hap : 0<pseudoModulus u F v x := hc.trans_le (le_of_not_gt ha)
    have hq := (pseudoModulus_pos_speed u F v x hFnonneg hap).1
    exact ((targetTrunc_contDiff c).contDiffAt.comp x
      (pseudoModulus_contDiffAt u F v x hu hF hap)).mul
      (direction_contDiffAt (gradientCoordinate u v) i x
        (fun i=>gradientCoordinate_contDiffAt u v i x hu) hq)

end Brezis
