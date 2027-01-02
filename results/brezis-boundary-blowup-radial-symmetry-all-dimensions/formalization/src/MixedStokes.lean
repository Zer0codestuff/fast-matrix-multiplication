import WeakMinors
import MixedForm

open Filter Set MeasureTheory Measure Finset
open scoped Topology BigOperators
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {μ : Measure V} [IsAddHaarMeasure μ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Row is the target component, column is the actual spatial direction. -/
noncomputable def jacobianComponents (v : ι → V) (Z : ι → V → ℝ) (x : V) :
    ι → ι → ℝ := fun i j => fderiv ℝ (Z i) x (v j)

noncomputable def mixedTargetEnergy (v : ι → V) (Φ Z : ι → V → ℝ) (x : V) : ℝ :=
  Algebra.pairFrob (jacobianComponents v Φ x) (Algebra.nullFlux (jacobianComponents v Z x))

/-- The actual target one-form pullback with an arbitrary exact correction
    dζ_ij, exactly as needed near the pseudo-gradient cutoff. -/
noncomputable def correctedForm (Φ Z : ι → V → ℝ) (ζ : ι → ι → V → ℝ)
    (i j : ι) (x a : V) : ℝ :=
  Φ i x*fderiv ℝ (Z j) x a-Φ j x*fderiv ℝ (Z i) x a+
    fderiv ℝ (ζ i j) x a

noncomputable def correctedPair (ξ : V → ℝ) (v : ι → V) (Φ Z : ι → V → ℝ)
    (ζ : ι → ι → V → ℝ) (i j : ι) (x : V) : ℝ :=
  fderiv ℝ ξ x (v i)*correctedForm Φ Z ζ i j x (v j) -
    fderiv ℝ ξ x (v j)*correctedForm Φ Z ζ i j x (v i)

noncomputable def weightedMinor (ξ : V → ℝ) (v : ι → V) (Φ Z : ι → V → ℝ)
    (i j : ι) (x : V) : ℝ :=
  ξ x*Algebra.mixedMinor (jacobianComponents v Φ x) (jacobianComponents v Z x) i j

theorem weightedMinor_integrable (ξ : V → ℝ) (v : ι → V) (Φ Z : ι → V → ℝ)
    (i j : ι) (hξ : ContDiff ℝ 1 ξ) (hξs : HasCompactSupport ξ)
    (hΦ : ∀ i, ContDiff ℝ 1 (Φ i)) (hZ : ∀ i, ContDiff ℝ 1 (Z i)) :
    Integrable (weightedMinor ξ v Φ Z i j) μ := by
  let B := fun x => Algebra.mixedMinor (jacobianComponents v Φ x) (jacobianComponents v Z x) i j
  have hc : Continuous B := by
    unfold B Algebra.mixedMinor jacobianComponents
    exact ((((continuous_directional_deriv _ _ (hΦ i)).mul (continuous_directional_deriv _ _ (hZ j))).sub
      ((continuous_directional_deriv _ _ (hΦ i)).mul (continuous_directional_deriv _ _ (hZ j)))).sub
      ((continuous_directional_deriv _ _ (hΦ j)).mul (continuous_directional_deriv _ _ (hZ i)))).add
      ((continuous_directional_deriv _ _ (hΦ j)).mul (continuous_directional_deriv _ _ (hZ i)))
  exact (hξ.continuous.mul hc).integrable_of_hasCompactSupport hξs.mul_right

theorem continuous_correctedForm (Φ Z : ι → V → ℝ) (ζ : ι → ι → V → ℝ)
    (i j : ι) (a : V)
    (hΦ : ∀ i, ContDiff ℝ 1 (Φ i)) (hZ : ∀ i, ContDiff ℝ 1 (Z i))
    (hζ : ∀ i j, ContDiff ℝ 1 (ζ i j)) :
    Continuous (fun x => correctedForm Φ Z ζ i j x a) := by
  exact (((hΦ i).continuous.mul (continuous_directional_deriv _ _ (hZ j))).sub
      ((hΦ j).continuous.mul (continuous_directional_deriv _ _ (hZ i)))).add
      (continuous_directional_deriv _ _ (hζ i j))

theorem correctedPair_integrable (ξ : V → ℝ) (v : ι → V) (Φ Z : ι → V → ℝ)
    (ζ : ι → ι → V → ℝ) (i j : ι) (hξ : ContDiff ℝ 1 ξ) (hξs : HasCompactSupport ξ)
    (hΦ : ∀ i, ContDiff ℝ 1 (Φ i)) (hZ : ∀ i, ContDiff ℝ 1 (Z i))
    (hζ : ∀ i j, ContDiff ℝ 1 (ζ i j)) :
    Integrable (correctedPair ξ v Φ Z ζ i j) μ := by
  have hA := ((continuous_directional_deriv ξ (v i) hξ).mul
      (continuous_correctedForm Φ Z ζ i j (v j) hΦ hZ hζ)).integrable_of_hasCompactSupport
        (μ:=μ) ((hξs.fderiv_apply ℝ (v i)).mul_right)
  have hB := ((continuous_directional_deriv ξ (v j) hξ).mul
      (continuous_correctedForm Φ Z ζ i j (v i) hΦ hZ hζ)).integrable_of_hasCompactSupport
        (μ:=μ) ((hξs.fderiv_apply ℝ (v j)).mul_right)
  exact hA.sub hB

/-- Pairwise localized weak Stokes with an arbitrary exact correction.
    The correction has exactly zero contribution, by the C1 null-minor
    identity; no assumption of twice differentiable pseudo-gradient. -/
theorem integral_weightedMinor_correctedPair (ξ : V → ℝ) (v : ι → V) (Φ Z : ι → V → ℝ)
    (ζ : ι → ι → V → ℝ) (i j : ι) (hξ : ContDiff ℝ 1 ξ) (hξs : HasCompactSupport ξ)
    (hΦ : ∀ i, ContDiff ℝ 1 (Φ i)) (hZ : ∀ i, ContDiff ℝ 1 (Z i))
    (hZs : ∀ i, HasCompactSupport (Z i)) (hζ : ∀ i j, ContDiff ℝ 1 (ζ i j))
    (hζs : ∀ i j, HasCompactSupport (ζ i j)) :
    (∫ x, weightedMinor ξ v Φ Z i j x ∂μ) =
      -(∫ x, correctedPair ξ v Φ Z ζ i j x ∂μ) := by
  let A : V → ℝ := fun x => ξ x*(fderiv ℝ (Φ i) x (v i)*fderiv ℝ (Z j) x (v j) -
    fderiv ℝ (Φ i) x (v j)*fderiv ℝ (Z j) x (v i))
  let B : V → ℝ := fun x => ξ x*(fderiv ℝ (Φ j) x (v i)*fderiv ℝ (Z i) x (v j) -
    fderiv ℝ (Φ j) x (v j)*fderiv ℝ (Z i) x (v i))
  let C : V → ℝ := fun x => Φ i x*(fderiv ℝ ξ x (v i)*fderiv ℝ (Z j) x (v j) -
    fderiv ℝ ξ x (v j)*fderiv ℝ (Z j) x (v i))
  let D : V → ℝ := fun x => Φ j x*(fderiv ℝ ξ x (v i)*fderiv ℝ (Z i) x (v j) -
    fderiv ℝ ξ x (v j)*fderiv ℝ (Z i) x (v i))
  let H : V → ℝ := fun x => fderiv ℝ ξ x (v i)*fderiv ℝ (ζ i j) x (v j) -
    fderiv ℝ ξ x (v j)*fderiv ℝ (ζ i j) x (v i)
  have hAc : Continuous A := hξ.continuous.mul (((continuous_directional_deriv _ _ (hΦ i)).mul
    (continuous_directional_deriv _ _ (hZ j))).sub ((continuous_directional_deriv _ _ (hΦ i)).mul
    (continuous_directional_deriv _ _ (hZ j))))
  have hBc : Continuous B := hξ.continuous.mul (((continuous_directional_deriv _ _ (hΦ j)).mul
    (continuous_directional_deriv _ _ (hZ i))).sub ((continuous_directional_deriv _ _ (hΦ j)).mul
    (continuous_directional_deriv _ _ (hZ i))))
  have hCc : Continuous C := (hΦ i).continuous.mul (((continuous_directional_deriv _ _ hξ).mul
    (continuous_directional_deriv _ _ (hZ j))).sub ((continuous_directional_deriv _ _ hξ).mul
    (continuous_directional_deriv _ _ (hZ j))))
  have hDc : Continuous D := (hΦ j).continuous.mul (((continuous_directional_deriv _ _ hξ).mul
    (continuous_directional_deriv _ _ (hZ i))).sub ((continuous_directional_deriv _ _ hξ).mul
    (continuous_directional_deriv _ _ (hZ i))))
  have hAi : Integrable A μ := hAc.integrable_of_hasCompactSupport hξs.mul_right
  have hBi : Integrable B μ := hBc.integrable_of_hasCompactSupport hξs.mul_right
  have hCi : Integrable C μ := hCc.integrable_of_hasCompactSupport
    ((((hξs.fderiv_apply ℝ (v i)).mul_right).sub ((hξs.fderiv_apply ℝ (v j)).mul_right)).mul_left)
  have hDi : Integrable D μ := hDc.integrable_of_hasCompactSupport
    ((((hξs.fderiv_apply ℝ (v i)).mul_right).sub ((hξs.fderiv_apply ℝ (v j)).mul_right)).mul_left)
  have hH1 : Integrable (fun x => fderiv ℝ ξ x (v i)*fderiv ℝ (ζ i j) x (v j)) μ :=
    ((continuous_directional_deriv _ _ hξ).mul (continuous_directional_deriv _ _ (hζ i j))).integrable_of_hasCompactSupport
      ((hξs.fderiv_apply ℝ (v i)).mul_right)
  have hH2 : Integrable (fun x => fderiv ℝ ξ x (v j)*fderiv ℝ (ζ i j) x (v i)) μ :=
    ((continuous_directional_deriv _ _ hξ).mul (continuous_directional_deriv _ _ (hζ i j))).integrable_of_hasCompactSupport
      ((hξs.fderiv_apply ℝ (v j)).mul_right)
  have hHi : Integrable H μ := hH1.sub hH2
  have hH0 : (∫ x, H x ∂μ)=0 := by
    change (∫ x, fderiv ℝ ξ x (v i)*fderiv ℝ (ζ i j) x (v j) -
      fderiv ℝ ξ x (v j)*fderiv ℝ (ζ i j) x (v i) ∂μ)=0
    rw [integral_sub hH1 hH2,integral_mixed_minor_C1 ξ (ζ i j) (v i) (v j) hξ (hζ i j) hξs (hζs i j),sub_self]
  have hAC : (∫ x, A x ∂μ)=-(∫ x, C x ∂μ) :=
    localized_mixed_minor_C1 ξ (Φ i) (Z j) (v i) (v j) hξ (hΦ i) (hZ j) hξs (hZs j)
  have hBD : (∫ x, B x ∂μ)=-(∫ x, D x ∂μ) :=
    localized_mixed_minor_C1 ξ (Φ j) (Z i) (v i) (v j) hξ (hΦ j) (hZ i) hξs (hZs i)
  have heq1 : weightedMinor ξ v Φ Z i j = A-B := by
    funext x
    unfold weightedMinor Algebra.mixedMinor jacobianComponents
    change _ = A x-B x
    dsimp [A,B]
    ring
  have heq2 : correctedPair ξ v Φ Z ζ i j = C-D+H := by
    funext x
    unfold correctedPair correctedForm
    change _ = C x-D x+H x
    dsimp [C,D,H]
    ring
  rw [heq1,heq2]
  change (∫ x, A x-B x ∂μ) = -(∫ x, C x-D x+H x ∂μ)
  have hadd : (∫ x, C x-D x+H x ∂μ) = (∫ x, C x-D x ∂μ) + (∫ x, H x ∂μ) :=
    integral_add (hCi.sub hDi) hHi
  rw [integral_sub hAi hBi,hadd,integral_sub hCi hDi,hH0,hAC,hBD]
  ring

/-- Actual integrated mixed target energy identity, including exact
    correction and all finite spatial/target components. -/
theorem integral_mixedTargetEnergy_stokes (ξ : V → ℝ) (v : ι → V) (Φ Z : ι → V → ℝ)
    (ζ : ι → ι → V → ℝ) (hξ : ContDiff ℝ 1 ξ) (hξs : HasCompactSupport ξ)
    (hΦ : ∀ i, ContDiff ℝ 1 (Φ i)) (hZ : ∀ i, ContDiff ℝ 1 (Z i))
    (hZs : ∀ i, HasCompactSupport (Z i)) (hζ : ∀ i j, ContDiff ℝ 1 (ζ i j))
    (hζs : ∀ i j, HasCompactSupport (ζ i j)) :
    (∫ x, ξ x*mixedTargetEnergy v Φ Z x ∂μ) =
      (∫ x, ∑ i, ∑ j, correctedPair ξ v Φ Z ζ i j x ∂μ)/2 := by
  have hI : ∀ i j, Integrable (weightedMinor ξ v Φ Z i j) μ :=
    fun i j => weightedMinor_integrable ξ v Φ Z i j hξ hξs hΦ hZ
  have hJ : ∀ i j, Integrable (correctedPair ξ v Φ Z ζ i j) μ :=
    fun i j => correctedPair_integrable ξ v Φ Z ζ i j hξ hξs hΦ hZ hζ
  have hpoint : (fun x => ξ x*mixedTargetEnergy v Φ Z x) =
    fun x => -(∑ i, ∑ j, weightedMinor ξ v Φ Z i j x)/2 := by
    funext x
    unfold mixedTargetEnergy weightedMinor
    rw [Algebra.mixed_form_sign]
    simp only [← mul_sum]
    ring
  rw [hpoint]
  simp only [div_eq_mul_inv,integral_mul_const,integral_neg]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j)),
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hJ i j))]
  simp only [integral_finsetSum _ (fun j _ => hI _ j),integral_finsetSum _ (fun j _ => hJ _ j)]
  simp_rw [integral_weightedMinor_correctedPair ξ v Φ Z ζ _ _ hξ hξs hΦ hZ hZs hζ hζs]
  simp [Finset.sum_neg_distrib]

/-- Actual integrated Caccioppoli estimate after the two local algebraic
    mixed-energy bounds. EW=ψE, DW=ψ|Z-m|², G bounds the spatial cutoff
    derivative and M bounds the normalized corrected pullback. The proof
    is the exact corrected Stokes identity and pointwise scalar Young. -/
theorem mixed_energy_caccioppoli (ξ : V → ℝ) (v : ι → V) (Φ Z : ι → V → ℝ)
    (ζ : ι → ι → V → ℝ) (EW DW G : V → ℝ) (M : ℝ)
    (hξ : ContDiff ℝ 1 ξ) (hξs : HasCompactSupport ξ)
    (hΦ : ∀ i, ContDiff ℝ 1 (Φ i)) (hZ : ∀ i, ContDiff ℝ 1 (Z i))
    (hZs : ∀ i, HasCompactSupport (Z i)) (hζ : ∀ i j, ContDiff ℝ 1 (ζ i j))
    (hζs : ∀ i j, HasCompactSupport (ζ i j))
    (hM : 0≤M) (hEW : ∀ x, 0≤EW x) (hDW : ∀ x, 0≤DW x) (hG : ∀ x, 0≤G x)
    (henergy : ∀ x, EW x≤2*mixedTargetEnergy v Φ Z x)
    (hcut : ∀ x i, |fderiv ℝ ξ x (v i)|≤G x)
    (hform : ∀ x i j k, |correctedForm Φ Z ζ i j x (v k)|≤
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
    have hh := mul_le_mul_of_nonneg_left (henergy x) (sq_nonneg (ξ x))
    linarith
  rw [hStokes] at hL
  have hL' : (∫ x, ξ x^2*EW x ∂μ) ≤ (∫ x,P x ∂μ) := by linarith
  have hpoint : ∀ x, P x≤ (ξ x^2*EW x)/2+8*K^2*(G x^2*DW x) := by
    intro x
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
        exact mul_le_mul h1 (hform x j k l) (abs_nonneg _) (mul_nonneg (by positivity) (hG x))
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
