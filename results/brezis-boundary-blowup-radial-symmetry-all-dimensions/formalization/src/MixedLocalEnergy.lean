import ActualMixedLocalBounds

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {μ : Measure V} [IsAddHaarMeasure μ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mixed_energy_caccioppoli_local (S : Set V) (ξ : V → ℝ) (v : ι → V) (Φ Z : ι → V → ℝ)
    (ζ : ι → ι → V → ℝ) (EW DW G : V → ℝ) (M : ℝ)
    (hξ : ContDiff ℝ 1 ξ) (hξs : HasCompactSupport ξ)
    (hΦ : ∀ i, ContDiff ℝ 1 (Φ i)) (hZ : ∀ i, ContDiff ℝ 1 (Z i))
    (hZs : ∀ i, HasCompactSupport (Z i)) (hζ : ∀ i j, ContDiff ℝ 1 (ζ i j))
    (hζs : ∀ i j, HasCompactSupport (ζ i j))
    (hM : 0≤M) (hEW : ∀ x, 0≤EW x) (hDW : ∀ x, 0≤DW x) (hG : ∀ x, 0≤G x)
    (hzero : ∀ x∉S,ξ x=0)
    (henergy : ∀ x∈S, EW x≤2*mixedTargetEnergy v Φ Z x)
    (hcut : ∀ x i, |fderiv ℝ ξ x (v i)|≤G x)
    (hform : ∀ x∈S,∀ i j k, |correctedForm Φ Z ζ i j x (v k)|≤
      M*Real.sqrt (EW x)*Real.sqrt (DW x))
    (hEI : Integrable (fun x => ξ x^2*EW x) μ)
    (hDI : Integrable (fun x => G x^2*DW x) μ) :
    (∫ x, ξ x^2*EW x ∂μ) ≤
      16*((Fintype.card ι : ℝ)^2*M)^2*(∫ x, G x^2*DW x ∂μ) := by
  let q : V → ℝ := ξ*ξ
  have hq : ContDiff ℝ 1 q := hξ.mul hξ
  have hqs : HasCompactSupport q := hξs.mul_right
  have hval : ∀ x, q x=ξ x^2 := by intro x; simp [q,pow_two]
  have hderiv : ∀ x a, fderiv ℝ q x a=2*ξ x*fderiv ℝ ξ x a := by
    intro x a
    have hh := ((hξ.differentiable (by norm_num) x).hasFDerivAt.mul
      (hξ.differentiable (by norm_num) x).hasFDerivAt).fderiv
    have heq : fderiv ℝ q x = ξ x • fderiv ℝ ξ x + ξ x • fderiv ℝ ξ x := hh
    rw [heq]
    change ξ x*fderiv ℝ ξ x a+ξ x*fderiv ℝ ξ x a=_
    ring
  let K : ℝ := (Fintype.card ι : ℝ)^2*M
  have hK : 0≤K := by dsimp [K]; positivity
  let P : V → ℝ := fun x => ∑ i, ∑ j, correctedPair q v Φ Z ζ i j x
  have hI : Integrable P μ := integrable_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => correctedPair_integrable q v Φ Z ζ i j hq hqs hΦ hZ hζ))
  have hStokes := integral_mixedTargetEnergy_stokes (μ:=μ) q v Φ Z ζ hq hqs hΦ hZ hZs hζ hζs
  change (∫ x, q x*mixedTargetEnergy v Φ Z x ∂μ) = (∫ x,P x ∂μ)/2 at hStokes
  have hMI : Integrable (fun x => q x*mixedTargetEnergy v Φ Z x) μ := by
    have hh : (fun x => q x*mixedTargetEnergy v Φ Z x) =
        fun x => -(∑ i, ∑ j, weightedMinor q v Φ Z i j x)/2 := by
      funext x
      unfold mixedTargetEnergy weightedMinor
      rw [Algebra.mixed_form_sign]
      simp only [← mul_sum]
      ring
    rw [hh]
    have hI' : Integrable (fun x => ∑ i, ∑ j, weightedMinor q v Φ Z i j x) μ :=
      integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
        weightedMinor_integrable q v Φ Z i j hq hqs hΦ hZ))
    exact hI'.neg.div_const 2
  have hL : (∫ x, ξ x^2*EW x ∂μ) ≤ 2*(∫ x,q x*mixedTargetEnergy v Φ Z x ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono hEI (hMI.const_mul _)
    intro x
    change ξ x^2*EW x ≤ 2*(q x*mixedTargetEnergy v Φ Z x)
    rw [hval]
    by_cases hx : x∈S
    · have hh := mul_le_mul_of_nonneg_left (henergy x hx) (sq_nonneg (ξ x))
      linarith
    · simp [hzero x hx]
  rw [hStokes] at hL
  have hL' : (∫ x, ξ x^2*EW x ∂μ) ≤ (∫ x,P x ∂μ) := by linarith
  have hpoint : ∀ x, P x≤ (ξ x^2*EW x)/2+8*K^2*(G x^2*DW x) := by
    intro x
    by_cases hx : x∉S
    · have hp : P x=0 := by
        unfold P correctedPair
        simp [hderiv,hzero x hx]
      rw [hp,hzero x hx]
      have hDWx := hDW x
      have hEWx := hEW x
      positivity
    have hxS : x∈S := not_not.mp hx
    let a := |ξ x| *Real.sqrt (EW x)
    let b := G x*Real.sqrt (DW x)
    have ha : 0≤a := by dsimp [a]; positivity
    have hb : 0≤b := mul_nonneg (hG x) (Real.sqrt_nonneg _)
    have hpair : ∀ i j, correctedPair q v Φ Z ζ i j x≤4*M*a*b := by
      intro i j
      have hbForm : 0≤M*Real.sqrt (EW x)*Real.sqrt (DW x) := by positivity
      have hB (i j k l : ι) : |fderiv ℝ q x (v i)*correctedForm Φ Z ζ j k x (v l)| ≤
          2*|ξ x| *G x*(M*Real.sqrt (EW x)*Real.sqrt (DW x)) := by
        have h1 : |fderiv ℝ q x (v i)|≤2*|ξ x| *G x := by
          rw [hderiv,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
          exact mul_le_mul_of_nonneg_left (hcut x i) (by positivity)
        rw [abs_mul]
        exact mul_le_mul h1 (hform x hxS j k l) (abs_nonneg _) (mul_nonneg (by positivity) (hG x))
      unfold correctedPair
      have hh := abs_sub (fderiv ℝ q x (v i)*correctedForm Φ Z ζ i j x (v j))
        (fderiv ℝ q x (v j)*correctedForm Φ Z ζ i j x (v i))
      have h1 := hB i i j j
      have h2 := hB j i j i
      have heq : (2*|ξ x| *G x*(M*Real.sqrt (EW x)*Real.sqrt (DW x)))*2=4*M*a*b := by
        dsimp [a,b]
        ring
      linarith [le_abs_self (fderiv ℝ q x (v i)*correctedForm Φ Z ζ i j x (v j) -
        fderiv ℝ q x (v j)*correctedForm Φ Z ζ i j x (v i))]
    have hsum : P x≤4*K*a*b := by
      have hh : (∑ i, ∑ j, correctedPair q v Φ Z ζ i j x) ≤
          ∑ i : ι, ∑ j : ι, 4*M*a*b := by
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
      have heq : (∑ i : ι, ∑ j : ι, 4*M*a*b) = 4*K*a*b := by
        simp [K]
        ring
      exact hh.trans_eq heq
    have ha2 : a^2=ξ x^2*EW x := by
      dsimp [a]
      rw [mul_pow,sq_abs,Real.sq_sqrt (hEW x)]
    have hb2 : b^2=G x^2*DW x := by
      dsimp [b]
      rw [mul_pow,Real.sq_sqrt (hDW x)]
    rw [←ha2,←hb2]
    have hy := sq_nonneg (a-4*K*b)
    nlinarith
  have hR : (∫ x,P x ∂μ) ≤
    (∫ x, ξ x^2*EW x ∂μ)/2+8*K^2*(∫ x,G x^2*DW x ∂μ) := by
    rw [← integral_div,← integral_const_mul,← integral_add (hEI.div_const 2) (hDI.const_mul _)]
    exact integral_mono hI ((hEI.div_const 2).add (hDI.const_mul _)) hpoint
  change _ ≤ 16*K^2*_
  linarith


end Brezis
