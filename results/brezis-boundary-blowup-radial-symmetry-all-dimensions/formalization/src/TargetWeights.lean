import MixedCoercivity
import MixedStokes
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Filter Set Finset
open scoped Topology BigOperators
namespace Brezis

/-- Smooth monotone cutoff on an arbitrary fixed scalar interval. -/
noncomputable def targetSwitch (a b x : ℝ) : ℝ :=
  Real.smoothTransition ((x-a)/(b-a))

theorem targetSwitch_contDiff (a b : ℝ) : ContDiff ℝ 1 (targetSwitch a b) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem targetSwitch_zero (a b x : ℝ) (hab : a<b) (hx : x≤a) : targetSwitch a b x=0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hab.le))

theorem targetSwitch_one (a b x : ℝ) (hab : a<b) (hx : b≤x) : targetSwitch a b x=1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith))

theorem targetSwitch_range (a b x : ℝ) : 0≤targetSwitch a b x ∧ targetSwitch a b x≤1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem targetSwitch_pos (a b x : ℝ) (hab : a<b) (hx : a<x) : 0<targetSwitch a b x :=
  Real.smoothTransition.pos_of_pos (div_pos (sub_pos.mpr hx) (sub_pos.mpr hab))

theorem targetSwitch_deriv (a b x : ℝ) :
    deriv (targetSwitch a b) x =
      deriv Real.smoothTransition ((x-a)/(b-a))/(b-a) := by
  have hh : HasDerivAt (fun t : ℝ => (t-a)/(b-a)) ((b-a)⁻¹) x := by
    simpa [one_div] using ((hasDerivAt_id x).sub_const a).div_const (b-a)
  have hc := (Real.smoothTransition.contDiff (n:=1)).differentiable (by norm_num)
    ((x-a)/(b-a)) |>.hasDerivAt
  have H := hc.comp x hh
  unfold targetSwitch
  simpa [div_eq_mul_inv,Function.comp_def] using H.deriv

theorem targetSwitch_deriv_nonneg (a b x : ℝ) (hab : a<b) :
    0≤deriv (targetSwitch a b) x := by
  rw [targetSwitch_deriv]
  exact div_nonneg Real.smoothTransition.monotone.deriv_nonneg (sub_nonneg.mpr hab.le)

theorem smoothTransition_deriv_bound :
    ∃ M : ℝ, 0<M ∧ ∀ x, deriv Real.smoothTransition x≤M := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n:=1)).continuous_deriv (by norm_num)
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image
    (hc.continuousOn : ContinuousOn (deriv Real.smoothTransition) (Icc 0 1))
  refine ⟨max B 1,lt_of_lt_of_le one_pos (le_max_right B 1),?_⟩
  intro x
  by_cases hx : x∈ Icc (0:ℝ) 1
  · exact (hB (mem_image_of_mem _ hx)).trans (le_max_left B 1)
  · have hnot : x<0 ∨ 1<x := by
      by_contra ht
      push_neg at ht
      exact hx ⟨ht.1,ht.2⟩
    have hz : deriv Real.smoothTransition x=0 := by
      rcases hnot with hh | hh
      · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds hh] with y hy
          exact Real.smoothTransition.zero_of_nonpos hy.le
        simpa using he.deriv_eq
      · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds hh] with y hy
          exact Real.smoothTransition.one_of_one_le hy.le
        simpa using he.deriv_eq
    rw [hz]
    exact zero_le_one.trans (le_max_right B 1)

theorem targetSwitch_deriv_upper (a b x M : ℝ) (hab : a<b)
    (hM : ∀ t, deriv Real.smoothTransition t≤M) :
    deriv (targetSwitch a b) x≤M/(b-a) := by
  rw [targetSwitch_deriv]
  exact div_le_div_of_nonneg_right (hM _) (sub_nonneg.mpr hab.le)

/-- The smooth scalar radial truncation of the pseudo-gradient modulus. -/
noncomputable def targetTrunc (c a : ℝ) : ℝ := a*targetSwitch c (2*c) a

theorem targetTrunc_contDiff (c : ℝ) : ContDiff ℝ 1 (targetTrunc c) :=
  contDiff_id.mul (targetSwitch_contDiff c (2*c))

theorem targetTrunc_zero (c a : ℝ) (hc : 0<c) (ha : a≤c) : targetTrunc c a=0 := by
  simp [targetTrunc,targetSwitch_zero c (2*c) a (by linarith) ha]

theorem targetTrunc_identity (c a : ℝ) (hc : 0<c) (ha : 2*c≤a) : targetTrunc c a=a := by
  simp [targetTrunc,targetSwitch_one c (2*c) a (by linarith) ha]

theorem targetTrunc_deriv (c a : ℝ) :
    deriv (targetTrunc c) a=targetSwitch c (2*c) a+a*deriv (targetSwitch c (2*c)) a := by
  have hh := (hasDerivAt_id a).mul (((targetSwitch_contDiff c (2*c)).differentiable (by norm_num) a).hasDerivAt)
  change deriv (id * targetSwitch c (2*c)) a = _
  simpa using hh.deriv

/-- For a>c the truncation derivative is positive and its exact div/curl
    coefficient remains between zero and one. -/
theorem targetTrunc_coefficient (c a q : ℝ) (hc : 0<c) (ha : c<a)
    (hq : 0<q) (haq : a≤q) :
    0<deriv (targetTrunc c) a ∧
    0≤1-targetTrunc c a*a/(deriv (targetTrunc c) a*q^2) ∧
    1-targetTrunc c a*a/(deriv (targetTrunc c) a*q^2)≤1 := by
  have hca : c<2*c := by linarith
  have hap : 0<a := hc.trans ha
  have hr := targetSwitch_pos c (2*c) a hca ha
  have hD := targetSwitch_deriv_nonneg c (2*c) a hca
  have h1 : targetSwitch c (2*c) a≤deriv (targetTrunc c) a := by
    rw [targetTrunc_deriv]
    linarith [mul_nonneg hap.le hD]
  have h2 := hr.trans_le h1
  have hN : 0≤targetTrunc c a*a := by unfold targetTrunc; positivity
  have hden : 0<deriv (targetTrunc c) a*q^2 := by positivity
  have he : targetTrunc c a*a≤deriv (targetTrunc c) a*q^2 := by
    change a*targetSwitch c (2*c) a*a ≤ deriv (targetTrunc c) a*q^2
    have hs : a^2≤q^2 := by nlinarith
    have h := mul_le_mul hs h1 hr.le (sq_nonneg q)
    nlinarith
  exact ⟨h2,sub_nonneg.mpr ((div_le_iff₀ hden).mpr (by simpa using he)),
    by linarith [div_nonneg hN hden.le]⟩

/-- Equivalent simpler weight for the mixed-energy proof:
    η+(1−η)S((|z-m|²−τ²/4)/(3τ²/4)).
    Its derivative is O(τ^-2), so η≫ε suffices instead of the logarithmic
    derivative bound in the original mathematical presentation. -/
noncomputable def meanWeight (η τ s : ℝ) : ℝ :=
  η+(1-η)*targetSwitch (τ^2/4) (τ^2) s

theorem meanWeight_contDiff (η τ : ℝ) : ContDiff ℝ 1 (meanWeight η τ) :=
  contDiff_const.add (contDiff_const.mul (targetSwitch_contDiff (τ^2/4) (τ^2)))

theorem meanWeight_range (η τ s : ℝ) (hη : 0<η) (hη1 : η≤1) :
    η≤meanWeight η τ s ∧ meanWeight η τ s≤1 := by
  have h := targetSwitch_range (τ^2/4) (τ^2) s
  unfold meanWeight
  have h1 := mul_nonneg (sub_nonneg.mpr hη1) h.1
  have h2 := mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr hη1)
  constructor <;> linarith

theorem meanWeight_low (η τ s : ℝ) (hτ : 0<τ) (hs : s≤τ^2/4) :
    meanWeight η τ s=η := by
  unfold meanWeight
  rw [targetSwitch_zero _ _ _ (by nlinarith) hs,mul_zero,add_zero]

theorem meanWeight_high (η τ s : ℝ) (hτ : 0<τ) (hs : τ^2≤s) :
    meanWeight η τ s=1 := by
  unfold meanWeight
  rw [targetSwitch_one _ _ _ (by nlinarith) hs,mul_one]
  ring

theorem meanWeight_deriv (η τ s : ℝ) :
    deriv (meanWeight η τ) s=(1-η)*deriv (targetSwitch (τ^2/4) (τ^2)) s := by
  have hh := (((targetSwitch_contDiff (τ^2/4) (τ^2)).differentiable (by norm_num) s).hasDerivAt.const_mul
    (1-η)).const_add η
  have hd : HasDerivAt (meanWeight η τ) ((1-η)*deriv (targetSwitch (τ^2/4) (τ^2)) s) s := hh
  exact hd.deriv

/-- β=2ψ'(s), s=|Z−m|² has the exact sign and bounded βs, uniformly η. -/
theorem meanWeight_beta_bound (η τ s M : ℝ) (hη : 0<η) (hη1 : η≤1)
    (hτ : 0<τ) (hs : 0≤s) (hsτ : s≤τ^2) (hM : 0<M)
    (hbound : ∀ t, deriv Real.smoothTransition t≤M) :
    0≤2*deriv (meanWeight η τ) s ∧ 2*deriv (meanWeight η τ) s*s≤(8/3)*M := by
  have hab : τ^2/4<τ^2 := by nlinarith
  have hD := targetSwitch_deriv_nonneg (τ^2/4) (τ^2) s hab
  have hU := targetSwitch_deriv_upper (τ^2/4) (τ^2) s M hab hbound
  rw [meanWeight_deriv]
  have hηn : 0≤1-η := sub_nonneg.mpr hη1
  have hηle : 1-η≤1 := by linarith
  have h1 := mul_nonneg hηn hD
  have h2 := mul_le_mul_of_nonneg_right hηle hD
  have h3 := mul_le_mul_of_nonneg_left hsτ (by positivity : 0≤deriv (targetSwitch (τ^2/4) (τ^2)) s)
  have h4 := (le_div_iff₀ (sub_pos.mpr hab)).mp hU
  constructor
  · positivity
  · have h5 := mul_le_mul_of_nonneg_right h2 hs
    nlinarith

theorem targetSwitch_deriv_zero_low (a b x : ℝ) (hab : a<b) (hx : x≤a) :
    deriv (targetSwitch a b) x=0 := by
  have hm : IsLocalMin (targetSwitch a b) x := by
    filter_upwards with y
    rw [targetSwitch_zero a b x hab hx]
    exact (targetSwitch_range a b y).1
  exact hm.deriv_eq_zero

theorem targetSwitch_deriv_zero_high (a b x : ℝ) (hab : a<b) (hx : b≤x) :
    deriv (targetSwitch a b) x=0 := by
  have hm : IsLocalMax (targetSwitch a b) x := by
    filter_upwards with y
    rw [targetSwitch_one a b x hab hx]
    exact (targetSwitch_range a b y).2
  exact hm.deriv_eq_zero

theorem meanWeight_deriv_high (η τ s : ℝ) (hτ : 0<τ) (hs : τ^2≤s) :
    deriv (meanWeight η τ) s=0 := by
  rw [meanWeight_deriv,targetSwitch_deriv_zero_high _ _ _ (by nlinarith) hs,mul_zero]

end Brezis
