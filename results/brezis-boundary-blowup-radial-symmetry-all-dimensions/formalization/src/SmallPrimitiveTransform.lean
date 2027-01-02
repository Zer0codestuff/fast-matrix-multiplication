import BernsteinBall

open Filter Set MeasureTheory Measure Metric Finset intervalIntegral
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution Interval
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

noncomputable def primitiveWeight (F : ℝ→ℝ) (m t : ℝ) : ℝ :=
  Real.exp (-F t/m^2)

noncomputable def primitiveTransform (F : ℝ→ℝ) (m s₀ t : ℝ) : ℝ :=
  s₀+∫ s in s₀..t,primitiveWeight F m s

theorem primitiveWeight_continuous (F : ℝ→ℝ) (m : ℝ) (hF : Continuous F) :
    Continuous (primitiveWeight F m) :=
  Real.continuous_exp.comp (hF.neg.div_const _)

theorem primitiveTransform_hasDerivAt (F : ℝ→ℝ) (m s₀ t : ℝ)
    (hF : Continuous F) :
    HasDerivAt (primitiveTransform F m s₀) (primitiveWeight F m t) t := by
  have hc := primitiveWeight_continuous F m hF
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable s₀ t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add s₀

theorem primitiveWeight_hasDerivAt (F f : ℝ→ℝ) (m t : ℝ)
    (hF : HasDerivAt F (f t) t) :
    HasDerivAt (primitiveWeight F m) (primitiveWeight F m t*(-f t/m^2)) t :=
  ((hF.neg).div_const (m^2)).exp

theorem primitiveTransform_C2 (F f : ℝ→ℝ) (m s₀ : ℝ)
    (hf : Continuous f) (hF : ∀ t,HasDerivAt F (f t) t) :
    ContDiff ℝ 2 (primitiveTransform F m s₀) := by
  have hc : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr
    ⟨fun t=>(hF t).differentiableAt,by have he : deriv F=f := funext (fun t=>(hF t).deriv); rw [he]; exact hf⟩
  have hd : deriv (primitiveTransform F m s₀)=primitiveWeight F m :=
    funext (fun t=>(primitiveTransform_hasDerivAt F m s₀ t hc.continuous).deriv)
  change ContDiff ℝ (1+1) (primitiveTransform F m s₀)
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun t=>(primitiveTransform_hasDerivAt F m s₀ t hc.continuous).differentiableAt,?_,?_⟩
  · simp
  · rw [hd]
    exact (hc.neg.div_const _).exp

/-- Uniform closeness to the identity without any derivative bound on F. -/
theorem primitiveTransform_close (F : ℝ→ℝ) (m s₀ t ε : ℝ)
    (hm : 0<m) (hst : s₀≤t) (hF : Continuous F)
    (hbound : ∀ s∈Icc s₀ t,0≤F s ∧ F s≤ε) :
    0≤t-primitiveTransform F m s₀ t ∧
      t-primitiveTransform F m s₀ t≤(t-s₀)*ε/m^2 := by
  have hc := primitiveWeight_continuous F m hF
  have hi := hc.intervalIntegrable (μ:=volume) s₀ t
  have h1 : (∫ s in s₀..t,primitiveWeight F m s)≤∫ _ in s₀..t,(1:ℝ) :=
    intervalIntegral.integral_mono_on hst hi intervalIntegrable_const (fun s hs=>
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hbound s hs).1) (sq_nonneg _)))
  have h2 : (∫ _ in s₀..t,1-ε/m^2)≤∫ s in s₀..t,primitiveWeight F m s :=
    intervalIntegral.integral_mono_on hst intervalIntegrable_const hi (fun s hs=>by
      have hh := Real.add_one_le_exp (-F s/m^2)
      have hd : -ε/m^2≤-F s/m^2 := div_le_div_of_nonneg_right (neg_le_neg (hbound s hs).2) (sq_nonneg _)
      change 1-ε/m^2≤Real.exp (-F s/m^2)
      rw [neg_div,neg_div] at hd
      exact (show 1-ε/m^2≤-F s/m^2+1 by rw [neg_div]; linarith).trans hh)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at h1
  rw [intervalIntegral.integral_const,smul_eq_mul] at h2
  unfold primitiveTransform
  constructor
  · linarith
  · have hh : (t-s₀)*(1-ε/m^2)=(t-s₀)-(t-s₀)*ε/m^2 := by ring
    rw [hh] at h2
    linarith

theorem primitiveTransform_laplacian (u : V→ℝ) (F f : ℝ→ℝ) (m s₀ : ℝ) (x : V)
    (hu : ContDiffAt ℝ 2 u x) (hf : Continuous f) (hF : ∀ t,HasDerivAt F (f t) t)
    (hPDE : (Δ u) x=f (u x)) :
    (Δ (primitiveTransform F m s₀ ∘ u)) x=
      primitiveWeight F m (u x)*f (u x)*(1-gradientSquare u x/m^2) := by
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun t=>(hF t).continuousAt)
  have h1 : deriv (primitiveTransform F m s₀)=primitiveWeight F m :=
    funext (fun t=>(primitiveTransform_hasDerivAt F m s₀ t hFc).deriv)
  have hc := primitiveTransform_C2 F f m s₀ hf hF
  rw [laplacian_scalar_comp u (primitiveTransform F m s₀) x hu hc.contDiffAt,h1,
    (primitiveWeight_hasDerivAt F f m (u x) (hF _)).deriv,hPDE]
  ring

theorem primitiveTransform_gradientSquare (u : V→ℝ) (F : ℝ→ℝ) (m s₀ : ℝ) (x : V)
    (hu : DifferentiableAt ℝ u x) (hF : Continuous F) :
    gradientSquare (primitiveTransform F m s₀ ∘ u) x=
      (primitiveWeight F m (u x))^2*gradientSquare u x := by
  have hh := (primitiveTransform_hasDerivAt F m s₀ (u x) hF).comp_hasFDerivAt x hu.hasFDerivAt
  unfold gradientSquare
  rw [hh.fderiv,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change (primitiveWeight F m (u x)*fderiv ℝ u x (stdOrthonormalBasis ℝ V i))^2=_
  ring

/-- At every lower contact of the actual transformed classical solution,
    a lower test with nonzero prescribed gradient scale m cannot have a
    strictly positive Laplacian. This is the small-primitive viscosity
    harmonic compactness mechanism, with no inverse ODE. -/
theorem primitiveTransform_lower_contact (u φ : V→ℝ) (F f : ℝ→ℝ)
    (m s₀ : ℝ) (x : V) (hm : 0<m)
    (hu : ContDiffAt ℝ 2 u x) (hφ : ContDiffAt ℝ 2 φ x)
    (hf : Continuous f) (hF : ∀ t,HasDerivAt F (f t) t)
    (hPDE : (Δ u) x=f (u x)) (hfn : 0≤f (u x)) (hFn : 0≤F (u x))
    (hmin : IsLocalMin (primitiveTransform F m s₀ ∘ u-φ) x)
    (hmgrad : m^2≤gradientSquare φ x) : (Δ φ) x≤0 := by
  let w := primitiveTransform F m s₀ ∘ u
  have hc : ContDiffAt ℝ 2 w x := (primitiveTransform_C2 F f m s₀ hf hF).contDiffAt.comp x hu
  have hmin' : IsLocalMin (w-φ) x := hmin
  have hh := hmin'.fderiv_eq_zero
  rw [((hc.differentiableAt (by norm_num)).hasFDerivAt.sub
    (hφ.differentiableAt (by norm_num)).hasFDerivAt).fderiv] at hh
  have hder : fderiv ℝ w x=fderiv ℝ φ x := sub_eq_zero.mp hh
  have hgs : gradientSquare w x=gradientSquare φ x := by unfold gradientSquare; rw [hder]
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun t=>(hF t).continuousAt)
  have he := primitiveTransform_gradientSquare u F m s₀ x (hu.differentiableAt (by norm_num)) hFc
  change gradientSquare w x=_ at he
  rw [hgs] at he
  have hweight : primitiveWeight F m (u x)≤1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hFn) (sq_nonneg _))
  have hwp : 0<primitiveWeight F m (u x) := Real.exp_pos _
  have hw2 : primitiveWeight F m (u x)^2≤1 := by simpa using (sq_le_sq₀ hwp.le zero_le_one).mpr hweight
  have hug : 0≤gradientSquare u x := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hml : m^2≤gradientSquare u x := by
    calc
      _ ≤ gradientSquare φ x := hmgrad
      _ = _ := he
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hw2 hug
  have hΔw := primitiveTransform_laplacian u F f m s₀ x hu hf hF hPDE
  have hneg : 1-gradientSquare u x/m^2≤0 := sub_nonpos.mpr ((le_div_iff₀ (sq_pos_of_pos hm)).mpr (by simpa using hml))
  have hnon : (Δ w) x≤0 := by
    change (Δ w) x=_ at hΔw
    rw [hΔw]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hwp.le hfn) hneg
  have hminlap := laplacian_nonneg_of_local_min (w-φ) x (hc.sub hφ) hmin'
  rw [hc.laplacian_sub hφ] at hminlap
  linarith

end Brezis
