import Sp07.KernelDef
import Sp07.FourierInversion
import Sp07.TridiagonalSDP
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

open MeasureTheory Set Filter Topology Real Matrix
open scoped BigOperators ComplexConjugate

namespace Sp07

/-- Helper to align both function and derivative expression in `HasDerivAt`. -/
private lemma _root_.HasFDerivAtFilter.congr_fn_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {f' g' : E} {x : ℝ}
    (h : HasFDerivAtFilter f (ContinuousLinearMap.toSpanSingleton ℝ f') (𝓝 x ×ˢ pure x))
    (hfn : ∀ y, g y = f y) (hder : g' = f') : HasDerivAt g g' x := by
  rw [hder]
  exact HasDerivAt.congr_of_eventuallyEq h (Eventually.of_forall hfn)

/-- Continuity of a finite sum of continuous functions `ℝ → ℝ`. -/
private lemma continuous_sum_fin {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

/-! ## Section 1: Circle Wirtinger inequality and orthogonality -/

/-- A continuous function on `[0, 2π]` belongs to `L²(Ioc 0 (2π))`. -/
private lemma continuous_memLp_two_Ioc {g : ℝ → ℂ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hg.continuousOn
  have hfin : Fact (volume (Ioc (0 : ℝ) (2 * Real.pi)) < ⊤) := ⟨measure_Ioc_lt_top⟩
  refine MemLp.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  exact hC θ ⟨hθ.1.le, hθ.2⟩

/-- 1D complex circle Wirtinger inequality via Mathlib's Parseval identity and derivative Fourier
    coefficients: for a `C¹` `2π`-periodic function `g : ℝ → ℂ` with mean `μ`,
    `(2π)⁻¹ ∫_0^{2π} ‖g θ - μ‖² dθ ≤ (2π)⁻¹ ∫_0^{2π} ‖g' θ‖² dθ`. -/
theorem circle_wirtinger_complex {g g' : ℝ → ℂ}
    (hderiv : ∀ θ : ℝ, HasDerivAt g (g' θ) θ)
    (hg'_cont : Continuous g')
    (hper : g (2 * Real.pi) = g 0) :
    let μ : ℂ := (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g θ - μ‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g' θ‖ ^ 2 := by
  intro μ
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hg_cont : Continuous g := Differentiable.continuous fun θ => (hderiv θ).differentiableAt
  let h : ℝ → ℂ := fun θ => g θ - μ
  have hh_cont : Continuous h := hg_cont.sub continuous_const
  have hh_deriv : ∀ θ : ℝ, HasDerivAt h (g' θ) θ := fun θ =>
    ((hderiv θ).sub (hasDerivAt_const θ μ)).congr_fn_deriv (fun _ => rfl) (by simp)
  have hh_per : h (2 * Real.pi) = h 0 := by simp [h, hper]
  have hP_h := AddCircle.hasSum_sq_fourierCoeffOn h2pi (continuous_memLp_two_Ioc hh_cont)
  have hP_g' := AddCircle.hasSum_sq_fourierCoeffOn h2pi (continuous_memLp_two_Ioc hg'_cont)
  rw [sub_zero, smul_eq_mul] at hP_h hP_g'
  have hterm : ∀ k : ℤ,
      ‖AddCircle.fourierCoeffOn h2pi h k‖ ^ 2 ≤ ‖AddCircle.fourierCoeffOn h2pi g' k‖ ^ 2 := by
    intro k
    by_cases hk : k = 0
    · subst hk
      have h0 : AddCircle.fourierCoeffOn h2pi h 0 = 0 := by
        rw [AddCircle.fourierCoeffOn_eq_integral]
        simp only [sub_zero, neg_zero, AddCircle.fourier_zero, one_smul, Complex.real_smul]
        have hint_sub : ∫ x in (0 : ℝ)..(2 * Real.pi), h x =
            (∫ x in (0 : ℝ)..(2 * Real.pi), g x) - ∫ _ in (0 : ℝ)..(2 * Real.pi), μ :=
          intervalIntegral.integral_sub (hg_cont.intervalIntegrable 0 (2 * Real.pi))
            intervalIntegrable_const
        rw [hint_sub, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
        have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
          mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
        dsimp only [μ]
        have hcast : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; rfl
        rw [hcast]
        field_simp [hpi]
        ring
      rw [h0, norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
    · have hfc := AddCircle.fourierCoeffOn_of_hasDerivAt h2pi hk (fun θ _ => hh_deriv θ)
        (hg'_cont.intervalIntegrable 0 (2 * Real.pi))
      rw [hh_per, sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero] at hfc
      have hsimp : AddCircle.fourierCoeffOn h2pi h k =
          (1 / (Complex.I * (k : ℂ))) * AddCircle.fourierCoeffOn h2pi g' k := by
        rw [hfc]
        have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
          mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
        have hk_ne : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
        have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
        have hcast : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; rfl
        rw [hcast]
        field_simp [h2pi_ne, hk_ne, hI_ne]
      rw [hsimp, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_intCast]
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
        exact_mod_cast h1
      have hinv_le : (1 : ℝ) / |(k : ℝ)| ≤ 1 := (div_le_one (by linarith)).mpr hk1
      have hinv_nn : (0 : ℝ) ≤ 1 / |(k : ℝ)| := by positivity
      have hnorm_le : (1 / |(k : ℝ)|) * ‖AddCircle.fourierCoeffOn h2pi g' k‖ ≤
          ‖AddCircle.fourierCoeffOn h2pi g' k‖ := by
        calc _ ≤ 1 * ‖AddCircle.fourierCoeffOn h2pi g' k‖ :=
              mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
          _ = _ := one_mul _
      have hprod_nn : 0 ≤ (1 / |(k : ℝ)|) * ‖AddCircle.fourierCoeffOn h2pi g' k‖ :=
        mul_nonneg hinv_nn (norm_nonneg _)
      exact sq_le_sq' (by linarith [norm_nonneg (AddCircle.fourierCoeffOn h2pi g' k)]) hnorm_le
  rw [← hP_h.tsum_eq, ← hP_g'.tsum_eq]
  exact hP_h.summable.tsum_le_tsum hterm hP_g'.summable

/-- Coordinate sum formula for squared Euclidean norm in `EuclideanSpace ℂ (Fin n)`. -/
lemma euclidean_norm_sq_eq_sum {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    ‖v‖ ^ 2 = ∑ r : Fin n, ‖v r‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]

/-- Real/imaginary decomposition of squared norm in `EuclideanSpace ℂ (Fin n)`. -/
lemma euclidean_norm_sq_eq_sum_re_im {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    ‖v‖ ^ 2 = ∑ r : Fin n, ((v r).re ^ 2 + (v r).im ^ 2) := by
  rw [euclidean_norm_sq_eq_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Helper: ℝ-linear coordinate projection on `EuclideanSpace ℂ (Fin n)`. -/
private def evalCoord {n : ℕ} (r : Fin n) : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ where
  toLinearMap :=
    { toFun := fun v => v r
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  cont := (EuclideanSpace.proj r).continuous

private lemma evalCoord_apply {n : ℕ} (r : Fin n) (v : EuclideanSpace ℂ (Fin n)) :
    evalCoord r v = v r := rfl

/-- Interval integral commutes with coordinate projection on `EuclideanSpace ℂ (Fin n)`. -/
lemma intervalIntegral_coord {n : ℕ} {f : ℝ → EuclideanSpace ℂ (Fin n)} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (r : Fin n) :
    (∫ t in a..b, f t) r = ∫ t in a..b, f t r := by
  rw [← evalCoord_apply r]
  exact ((evalCoord r).intervalIntegral_comp_comm hf).symm

/-- Real-part continuous linear map `ℂ →L[ℝ] ℝ` applied to coordinate `r`. -/
private noncomputable def evalRe {n : ℕ} (r : Fin n) : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ :=
  Complex.reCLM.comp (evalCoord r)

/-- Imaginary-part continuous linear map `ℂ →L[ℝ] ℝ` applied to coordinate `r`. -/
private noncomputable def evalIm {n : ℕ} (r : Fin n) : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ :=
  Complex.imCLM.comp (evalCoord r)

private lemma intervalIntegral_coord_re {n : ℕ} {f : ℝ → EuclideanSpace ℂ (Fin n)} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (r : Fin n) :
    ((∫ t in a..b, f t) r).re = ∫ t in a..b, (f t r).re := by
  change evalRe r (∫ t in a..b, f t) = ∫ t in a..b, evalRe r (f t)
  exact ((evalRe r).intervalIntegral_comp_comm hf).symm

private lemma intervalIntegral_coord_im {n : ℕ} {f : ℝ → EuclideanSpace ℂ (Fin n)} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (r : Fin n) :
    ((∫ t in a..b, f t) r).im = ∫ t in a..b, (f t r).im := by
  change evalIm r (∫ t in a..b, f t) = ∫ t in a..b, evalIm r (f t)
  exact ((evalIm r).intervalIntegral_comp_comm hf).symm

/-- Real scalar orthogonality on the circle:
    `(2π)⁻¹ ∫_0^{2π} (f θ)² dθ = μ² + (2π)⁻¹ ∫_0^{2π} (f θ - μ)² dθ`. -/
lemma circle_orthogonality_real {f : ℝ → ℝ} (hf : Continuous f) :
    let μ : ℝ := (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ) ^ 2 =
      μ ^ 2 + (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ - μ) ^ 2 := by
  intro μ
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hexp : ∀ θ : ℝ, (f θ) ^ 2 = μ ^ 2 + 2 * μ * (f θ - μ) + (f θ - μ) ^ 2 := fun θ => by ring
  simp_rw [hexp]
  have h1 : IntervalIntegrable (fun _ : ℝ => μ ^ 2) volume 0 (2 * Real.pi) := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun θ : ℝ => 2 * μ * (f θ - μ)) volume 0 (2 * Real.pi) :=
    (show Continuous (fun θ => 2 * μ * (f θ - μ)) from
      continuous_const.mul (hf.sub continuous_const)).intervalIntegrable 0 (2 * Real.pi)
  have h3 : IntervalIntegrable (fun θ : ℝ => (f θ - μ) ^ 2) volume 0 (2 * Real.pi) :=
    (show Continuous (fun θ => (f θ - μ) ^ 2) from
      (hf.sub continuous_const).pow 2).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hf.intervalIntegrable 0 (2 * Real.pi)) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hzero : (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) - 2 * Real.pi * μ = 0 := by
    dsimp only [μ]; field_simp [hpi]; ring
  rw [hzero, mul_zero, add_zero]
  field_simp [hpi]

/-- Vector circle orthogonality in `EuclideanSpace ℂ (Fin n)`. -/
theorem circle_orthogonality {n : ℕ} {f : ℝ → EuclideanSpace ℂ (Fin n)} (hf : Continuous f) :
    let μ : EuclideanSpace ℂ (Fin n) := (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ‖ ^ 2 =
      ‖μ‖ ^ 2 + (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ - μ‖ ^ 2 := by
  intro μ
  have hf_int : IntervalIntegrable f volume 0 (2 * Real.pi) := hf.intervalIntegrable 0 (2 * Real.pi)
  have hcont_re : ∀ r : Fin n, Continuous (fun θ => (f θ r).re) := fun r =>
    Complex.continuous_re.comp ((evalCoord r).continuous.comp hf)
  have hcont_im : ∀ r : Fin n, Continuous (fun θ => (f θ r).im) := fun r =>
    Complex.continuous_im.comp ((evalCoord r).continuous.comp hf)
  have hμ_re : ∀ r : Fin n, (μ r).re = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ r).re := by
    intro r
    simp only [μ, PiLp.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rw [intervalIntegral_coord_re hf_int r]
  have hμ_im : ∀ r : Fin n, (μ r).im = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ r).im := by
    intro r
    simp only [μ, PiLp.smul_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rw [intervalIntegral_coord_im hf_int r]
  simp_rw [euclidean_norm_sq_eq_sum_re_im]
  have hiL : ∀ r : Fin n, IntervalIntegrable (fun θ => (f θ r).re ^ 2 + (f θ r).im ^ 2) volume 0 (2 * Real.pi) :=
    fun r => (show Continuous (fun θ => (f θ r).re ^ 2 + (f θ r).im ^ 2) from
      ((hcont_re r).pow 2).add ((hcont_im r).pow 2)).intervalIntegrable 0 (2 * Real.pi)
  have hiR : ∀ r : Fin n, IntervalIntegrable (fun θ => ((f θ - μ) r).re ^ 2 + ((f θ - μ) r).im ^ 2) volume 0 (2 * Real.pi) :=
    fun r => (show Continuous (fun θ => ((f θ - μ) r).re ^ 2 + ((f θ - μ) r).im ^ 2) from
      ((Complex.continuous_re.comp ((evalCoord r).continuous.comp (hf.sub continuous_const))).pow 2).add
      ((Complex.continuous_im.comp ((evalCoord r).continuous.comp (hf.sub continuous_const))).pow 2)).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_finsetSum (fun r _ => hiL r),
      intervalIntegral.integral_finsetSum (fun r _ => hiR r),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hre := circle_orthogonality_real (hcont_re r)
  have him := circle_orthogonality_real (hcont_im r)
  rw [← hμ_re r] at hre
  rw [← hμ_im r] at him
  rw [intervalIntegral.integral_add
        ((show Continuous (fun θ => (f θ r).re ^ 2) from (hcont_re r).pow 2).intervalIntegrable 0 (2 * Real.pi))
        ((show Continuous (fun θ => (f θ r).im ^ 2) from (hcont_im r).pow 2).intervalIntegrable 0 (2 * Real.pi))]
  have hsub_eq : ∀ θ : ℝ, ((f θ - μ) r).re ^ 2 + ((f θ - μ) r).im ^ 2 =
      ((f θ r).re - (μ r).re) ^ 2 + ((f θ r).im - (μ r).im) ^ 2 := fun θ => by
    simp [PiLp.sub_apply]
  simp_rw [hsub_eq]
  rw [intervalIntegral.integral_add
        ((show Continuous (fun θ => ((f θ r).re - (μ r).re) ^ 2) from
          ((hcont_re r).sub continuous_const).pow 2).intervalIntegrable 0 (2 * Real.pi))
        ((show Continuous (fun θ => ((f θ r).im - (μ r).im) ^ 2) from
          ((hcont_im r).sub continuous_const).pow 2).intervalIntegrable 0 (2 * Real.pi))]
  linarith

/-! ## Section 2: Polar unitary flow, Wirtinger energy bound (2), and Lipschitz/C¹ properties -/

/-- Polar parametrization `v(t, θ) = unitaryFlow F G α β x (t cos θ) (t sin θ)`. -/
noncomputable def vFlow {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (t θ : ℝ) : EuclideanSpace ℂ (Fin n) :=
  unitaryFlow F G α β x (t * Real.cos θ) (t * Real.sin θ)

/-- Circle mean `m(t) = (2π)⁻¹ ∫_0^{2π} v(t, θ) dθ`. -/
noncomputable def mFlow {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (t : ℝ) : EuclideanSpace ℂ (Fin n) :=
  (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), vFlow F G α β x t θ

/-- Zero-mean angular fluctuation `h(t, θ) = v(t, θ) - m(t)`. -/
noncomputable def hFlow {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (t θ : ℝ) : EuclideanSpace ℂ (Fin n) :=
  vFlow F G α β x t θ - mFlow F G α β x t

/-- Radial derivative `∂_t v(t, θ)`. -/
noncomputable def vtFlow {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (t θ : ℝ) : EuclideanSpace ℂ (Fin n) :=
  Real.cos θ • unitaryFlowDeriv1 F G α β x (t * Real.cos θ) (t * Real.sin θ) +
  Real.sin θ • unitaryFlowDeriv2 F G α β x (t * Real.cos θ) (t * Real.sin θ)

/-- Angular derivative `∂_θ v(t, θ)`. -/
noncomputable def vθFlow {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (t θ : ℝ) : EuclideanSpace ℂ (Fin n) :=
  (-t * Real.sin θ) • unitaryFlowDeriv1 F G α β x (t * Real.cos θ) (t * Real.sin θ) +
  (t * Real.cos θ) • unitaryFlowDeriv2 F G α β x (t * Real.cos θ) (t * Real.sin θ)

/-- Circle mean of radial derivative: `m'(t) = (2π)⁻¹ ∫_0^{2π} ∂_t v(t, θ) dθ`. -/
noncomputable def mtFlow {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (t : ℝ) : EuclideanSpace ℂ (Fin n) :=
  (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), vtFlow F G α β x t θ

lemma continuous_vFlow {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    Continuous (fun p : ℝ × ℝ => vFlow F G α β x p.1 p.2) := by
  unfold vFlow
  exact Continuous.comp (g := fun q : ℝ × ℝ => unitaryFlow F G α β x q.1 q.2)
    (f := fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
    (continuous_unitaryFlow F G α β x).1
    ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
      (continuous_fst.mul (Real.continuous_sin.comp continuous_snd)))

lemma continuous_vtFlow {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    Continuous (fun p : ℝ × ℝ => vtFlow F G α β x p.1 p.2) := by
  unfold vtFlow
  have hpair : Continuous (fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) :=
    (continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
      (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))
  have hc1 := Continuous.comp (g := fun q : ℝ × ℝ => unitaryFlowDeriv1 F G α β x q.1 q.2)
    (f := fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
    (continuous_unitaryFlow F G α β x).2.1 hpair
  have hc2 := Continuous.comp (g := fun q : ℝ × ℝ => unitaryFlowDeriv2 F G α β x q.1 q.2)
    (f := fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
    (continuous_unitaryFlow F G α β x).2.2 hpair
  exact ((Real.continuous_cos.comp continuous_snd).smul hc1).add
    ((Real.continuous_sin.comp continuous_snd).smul hc2)

lemma continuous_vθFlow {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    Continuous (fun p : ℝ × ℝ => vθFlow F G α β x p.1 p.2) := by
  unfold vθFlow
  have hpair : Continuous (fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) :=
    (continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
      (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))
  have hc1 := Continuous.comp (g := fun q : ℝ × ℝ => unitaryFlowDeriv1 F G α β x q.1 q.2)
    (f := fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
    (continuous_unitaryFlow F G α β x).2.1 hpair
  have hc2 := Continuous.comp (g := fun q : ℝ × ℝ => unitaryFlowDeriv2 F G α β x q.1 q.2)
    (f := fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
    (continuous_unitaryFlow F G α β x).2.2 hpair
  exact (((continuous_fst.neg).mul (Real.continuous_sin.comp continuous_snd)).smul hc1).add
    ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).smul hc2)

lemma continuous_mFlow {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    Continuous (mFlow F G α β x) := by
  unfold mFlow
  exact (continuous_const : Continuous fun _ : ℝ => (2 * Real.pi)⁻¹).smul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_vFlow F G α β x) 0 (2 * Real.pi))

lemma continuous_mtFlow {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    Continuous (mtFlow F G α β x) := by
  unfold mtFlow
  exact (continuous_const : Continuous fun _ : ℝ => (2 * Real.pi)⁻¹).smul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_vtFlow F G α β x) 0 (2 * Real.pi))

lemma continuous_hFlow {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    Continuous (fun p : ℝ × ℝ => hFlow F G α β x p.1 p.2) :=
  (continuous_vFlow F G α β x).sub
    (Continuous.comp (g := mFlow F G α β x) (f := Prod.fst) (continuous_mFlow F G α β x) continuous_fst)

/- Explicit one-variable continuity helpers (prevent `whnf` from ever unfolding `vFlow`/`vtFlow`/`hFlow`). -/
private lemma continuous_vFlow_θ {n : ℕ} (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (t : ℝ) :
    Continuous (fun θ => vFlow F G α β x t θ) :=
  Continuous.comp (g := fun p : ℝ × ℝ => vFlow F G α β x p.1 p.2) (f := fun θ => (t, θ))
    (continuous_vFlow F G α β x) (continuous_const.prodMk continuous_id)

private lemma continuous_vtFlow_θ {n : ℕ} (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (t : ℝ) :
    Continuous (fun θ => vtFlow F G α β x t θ) :=
  Continuous.comp (g := fun p : ℝ × ℝ => vtFlow F G α β x p.1 p.2) (f := fun θ => (t, θ))
    (continuous_vtFlow F G α β x) (continuous_const.prodMk continuous_id)

private lemma continuous_vtFlow_t {n : ℕ} (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (θ : ℝ) :
    Continuous (fun t => vtFlow F G α β x t θ) :=
  Continuous.comp (g := fun p : ℝ × ℝ => vtFlow F G α β x p.1 p.2) (f := fun t => (t, θ))
    (continuous_vtFlow F G α β x) (continuous_id.prodMk continuous_const)

private lemma continuous_vθFlow_θ {n : ℕ} (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (t : ℝ) :
    Continuous (fun θ => vθFlow F G α β x t θ) :=
  Continuous.comp (g := fun p : ℝ × ℝ => vθFlow F G α β x p.1 p.2) (f := fun θ => (t, θ))
    (continuous_vθFlow F G α β x) (continuous_const.prodMk continuous_id)

private lemma continuous_hFlow_θ {n : ℕ} (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (t : ℝ) :
    Continuous (fun θ => hFlow F G α β x t θ) :=
  Continuous.comp (g := fun p : ℝ × ℝ => hFlow F G α β x p.1 p.2) (f := fun θ => (t, θ))
    (continuous_hFlow F G α β x) (continuous_const.prodMk continuous_id)

private lemma continuous_vFlow_cell_pair {n : ℕ} (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (b : ℝ) (i : ℕ) :
    Continuous (fun p : ℝ × ℝ => vFlow F G α β x (b * ((i : ℝ) + p.1)) p.2) :=
  Continuous.comp (g := fun q : ℝ × ℝ => vFlow F G α β x q.1 q.2)
    (f := fun p : ℝ × ℝ => (b * ((i : ℝ) + p.1), p.2))
    (continuous_vFlow F G α β x)
    ((continuous_const.mul (continuous_const.add continuous_fst)).prodMk continuous_snd)

private lemma continuous_vtFlow_cell_pair {n : ℕ} (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (b : ℝ) (i : ℕ) :
    Continuous (fun p : ℝ × ℝ => vtFlow F G α β x (b * ((i : ℝ) + p.1)) p.2) :=
  Continuous.comp (g := fun q : ℝ × ℝ => vtFlow F G α β x q.1 q.2)
    (f := fun p : ℝ × ℝ => (b * ((i : ℝ) + p.1), p.2))
    (continuous_vtFlow F G α β x)
    ((continuous_const.mul (continuous_const.add continuous_fst)).prodMk continuous_snd)

private lemma continuous_hFlow_cell_pair {n : ℕ} (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (b : ℝ) (i : ℕ) :
    Continuous (fun p : ℝ × ℝ => hFlow F G α β x (b * ((i : ℝ) + p.1)) p.2) :=
  Continuous.comp (g := fun q : ℝ × ℝ => hFlow F G α β x q.1 q.2)
    (f := fun p : ℝ × ℝ => (b * ((i : ℝ) + p.1), p.2))
    (continuous_hFlow F G α β x)
    ((continuous_const.mul (continuous_const.add continuous_fst)).prodMk continuous_snd)

private lemma continuous_vFlow_cell_s {n : ℕ} (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (b : ℝ) (i : ℕ) (θ : ℝ) :
    Continuous (fun s => vFlow F G α β x (b * ((i : ℝ) + s)) θ) :=
  Continuous.comp (g := fun p : ℝ × ℝ => vFlow F G α β x (b * ((i : ℝ) + p.1)) p.2)
    (f := fun s => (s, θ)) (continuous_vFlow_cell_pair F G α β x b i)
    (continuous_id.prodMk continuous_const)

private lemma continuous_hFlow_cell_s {n : ℕ} (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (b : ℝ) (i : ℕ) (θ : ℝ) :
    Continuous (fun s => hFlow F G α β x (b * ((i : ℝ) + s)) θ) :=
  Continuous.comp (g := fun p : ℝ × ℝ => hFlow F G α β x (b * ((i : ℝ) + p.1)) p.2)
    (f := fun s => (s, θ)) (continuous_hFlow_cell_pair F G α β x b i)
    (continuous_id.prodMk continuous_const)

private lemma continuous_mFlow_cell_s {n : ℕ} (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (b : ℝ) (i : ℕ) :
    Continuous (fun s => mFlow F G α β x (b * ((i : ℝ) + s))) :=
  Continuous.comp (g := mFlow F G α β x) (f := fun s => b * ((i : ℝ) + s))
    (continuous_mFlow F G α β x) (continuous_const.mul (continuous_const.add continuous_id))

lemma norm_vFlow {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (t θ : ℝ) :
    ‖vFlow F G α β x t θ‖ = ‖x‖ :=
  norm_unitaryFlow F G α β x (t * Real.cos θ) (t * Real.sin θ)

lemma norm_mFlow_le {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (t : ℝ) :
    ‖mFlow F G α β x t‖ ≤ ‖x‖ := by
  unfold mFlow
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have h1 : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), vFlow F G α β x t θ‖ ≤
      ∫ _ in (0 : ℝ)..(2 * Real.pi), ‖x‖ := by
    calc _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖vFlow F G α β x t θ‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by positivity)
      _ = ∫ _ in (0 : ℝ)..(2 * Real.pi), ‖x‖ := by
          congr 1; ext θ; exact norm_vFlow F G α β x t θ
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * ‖x‖) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ‖x‖ := by field_simp [Real.pi_pos.ne']

lemma hasDerivAt_vFlow_t {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (t θ : ℝ) :
    HasDerivAt (fun s => vFlow F G α β x s θ) (vtFlow F G α β x t θ) t :=
  (hasDerivAt_unitaryFlow_polar F G α β x t θ).1

lemma hasDerivAt_vFlow_θ {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (t θ : ℝ) :
    HasDerivAt (fun φ => vFlow F G α β x t φ) (vθFlow F G α β x t θ) θ :=
  (hasDerivAt_unitaryFlow_polar F G α β x t θ).2

/-- FTC + Fubini gives exact derivative of `mFlow`: `HasDerivAt (mFlow ...) (mtFlow ... t) t`. -/
theorem hasDerivAt_mFlow {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (t : ℝ) :
    HasDerivAt (mFlow F G α β x) (mtFlow F G α β x t) t := by
  have hm_eq : ∀ u : ℝ, mFlow F G α β x u =
      mFlow F G α β x 0 + ∫ s in (0 : ℝ)..u, mtFlow F G α β x s := by
    intro u
    apply PiLp.ext; intro r
    apply Complex.ext
    · have hL : (mFlow F G α β x u r).re - (mFlow F G α β x 0 r).re =
          ((∫ s in (0 : ℝ)..u, mtFlow F G α β x s) r).re := by
        have h1 : (mFlow F G α β x u r).re - (mFlow F G α β x 0 r).re =
            (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ((vFlow F G α β x u θ r).re - (vFlow F G α β x 0 θ r).re) := by
          simp only [mFlow, PiLp.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          rw [intervalIntegral_coord_re ((continuous_vFlow_θ F G α β x u).intervalIntegrable 0 (2 * Real.pi)) r,
              intervalIntegral_coord_re ((continuous_vFlow_θ F G α β x 0).intervalIntegrable 0 (2 * Real.pi)) r,
              ← mul_sub, ← intervalIntegral.integral_sub
                ((show Continuous (fun θ => (vFlow F G α β x u θ r).re) from
                  Complex.continuous_re.comp ((evalCoord r).continuous.comp (continuous_vFlow_θ F G α β x u))).intervalIntegrable 0 (2 * Real.pi))
                ((show Continuous (fun θ => (vFlow F G α β x 0 θ r).re) from
                  Complex.continuous_re.comp ((evalCoord r).continuous.comp (continuous_vFlow_θ F G α β x 0))).intervalIntegrable 0 (2 * Real.pi))]
        have hftc : ∀ θ : ℝ, (vFlow F G α β x u θ r).re - (vFlow F G α β x 0 θ r).re =
            ∫ s in (0 : ℝ)..u, (vtFlow F G α β x s θ r).re := fun θ => by
          have hd : ∀ s ∈ uIcc (0 : ℝ) u, HasDerivAt (fun w => (vFlow F G α β x w θ r).re)
              ((vtFlow F G α β x s θ r).re) s := fun s _ =>
            (evalRe r).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_vFlow_t F G α β x s θ)
          exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((show Continuous (fun s => (vtFlow F G α β x s θ r).re) from
              Complex.continuous_re.comp ((evalCoord r).continuous.comp (continuous_vtFlow_t F G α β x θ))).intervalIntegrable 0 u)).symm
        rw [h1]
        simp_rw [hftc]
        have hcont_re : Continuous (Function.uncurry fun s θ : ℝ => (vtFlow F G α β x s θ r).re) :=
          Complex.continuous_re.comp ((evalCoord r).continuous.comp (continuous_vtFlow F G α β x))
        rw [← intervalIntegral_swap_continuous hcont_re, ← intervalIntegral.integral_const_mul,
            intervalIntegral_coord_re ((continuous_mtFlow F G α β x).intervalIntegrable 0 u) r]
        refine intervalIntegral.integral_congr fun s _ => ?_
        simp only [mtFlow, PiLp.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        rw [intervalIntegral_coord_re ((continuous_vtFlow_θ F G α β x s).intervalIntegrable 0 (2 * Real.pi)) r]
      simp only [PiLp.add_apply, Complex.add_re]
      linarith
    · have hL : (mFlow F G α β x u r).im - (mFlow F G α β x 0 r).im =
          ((∫ s in (0 : ℝ)..u, mtFlow F G α β x s) r).im := by
        have h1 : (mFlow F G α β x u r).im - (mFlow F G α β x 0 r).im =
            (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ((vFlow F G α β x u θ r).im - (vFlow F G α β x 0 θ r).im) := by
          simp only [mFlow, PiLp.smul_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
          rw [intervalIntegral_coord_im ((continuous_vFlow_θ F G α β x u).intervalIntegrable 0 (2 * Real.pi)) r,
              intervalIntegral_coord_im ((continuous_vFlow_θ F G α β x 0).intervalIntegrable 0 (2 * Real.pi)) r,
              ← mul_sub, ← intervalIntegral.integral_sub
                ((show Continuous (fun θ => (vFlow F G α β x u θ r).im) from
                  Complex.continuous_im.comp ((evalCoord r).continuous.comp (continuous_vFlow_θ F G α β x u))).intervalIntegrable 0 (2 * Real.pi))
                ((show Continuous (fun θ => (vFlow F G α β x 0 θ r).im) from
                  Complex.continuous_im.comp ((evalCoord r).continuous.comp (continuous_vFlow_θ F G α β x 0))).intervalIntegrable 0 (2 * Real.pi))]
        have hftc : ∀ θ : ℝ, (vFlow F G α β x u θ r).im - (vFlow F G α β x 0 θ r).im =
            ∫ s in (0 : ℝ)..u, (vtFlow F G α β x s θ r).im := fun θ => by
          have hd : ∀ s ∈ uIcc (0 : ℝ) u, HasDerivAt (fun w => (vFlow F G α β x w θ r).im)
              ((vtFlow F G α β x s θ r).im) s := fun s _ =>
            (evalIm r).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_vFlow_t F G α β x s θ)
          exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((show Continuous (fun s => (vtFlow F G α β x s θ r).im) from
              Complex.continuous_im.comp ((evalCoord r).continuous.comp (continuous_vtFlow_t F G α β x θ))).intervalIntegrable 0 u)).symm
        rw [h1]
        simp_rw [hftc]
        have hcont_im : Continuous (Function.uncurry fun s θ : ℝ => (vtFlow F G α β x s θ r).im) :=
          Complex.continuous_im.comp ((evalCoord r).continuous.comp (continuous_vtFlow F G α β x))
        rw [← intervalIntegral_swap_continuous hcont_im, ← intervalIntegral.integral_const_mul,
            intervalIntegral_coord_im ((continuous_mtFlow F G α β x).intervalIntegrable 0 u) r]
        refine intervalIntegral.integral_congr fun s _ => ?_
        simp only [mtFlow, PiLp.smul_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        rw [intervalIntegral_coord_im ((continuous_vtFlow_θ F G α β x s).intervalIntegrable 0 (2 * Real.pi)) r]
      simp only [PiLp.add_apply, Complex.add_im]
      linarith
  have hd_int : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, mtFlow F G α β x s) (mtFlow F G α β x t) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((continuous_mtFlow F G α β x).intervalIntegrable 0 t)
      ((continuous_mtFlow F G α β x).stronglyMeasurableAtFilter volume (𝓝 t))
      (continuous_mtFlow F G α β x).continuousAt
  exact ((hasDerivAt_const t (mFlow F G α β x 0)).add hd_int).congr_fn_deriv
    (fun u => hm_eq u) (by simp)

/-- Pointwise polar derivative energy bound on `vFlow`:
    `‖∂_t v(t, θ)‖² + t⁻² ‖∂_θ v(t, θ)‖² ≤ D²` for `t ≠ 0`, and `‖∂_t v(t, θ)‖ ≤ D` everywhere. -/
lemma pointwise_polar_deriv_energy {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (D : ℝ) (hD : 0 ≤ D)
    (hx : ‖x‖ = 1)
    (hJ : ∀ w : EuclideanSpace ℂ (Fin n),
      let E := F.1 * Matrix.diagonal α * F.1ᴴ - G.1 * Matrix.diagonal β * G.1ᴴ
      ‖toEuclideanLin E w‖ ^ 2 + ‖toEuclideanLin Eᴴ w‖ ^ 2 ≤ 2 * D ^ 2 * ‖w‖ ^ 2)
    (t θ : ℝ) :
    ‖vtFlow F G α β x t θ‖ ≤ D ∧
    (t ≠ 0 → ‖vtFlow F G α β x t θ‖ ^ 2 + t⁻¹ ^ 2 * ‖vθFlow F G α β x t θ‖ ^ 2 ≤ D ^ 2) := by
  set u1 := unitaryFlowDeriv1 F G α β x (t * Real.cos θ) (t * Real.sin θ)
  set u2 := unitaryFlowDeriv2 F G α β x (t * Real.cos θ) (t * Real.sin θ)
  have he := deriv_energy_unitaryFlow F G α β rfl rfl hJ hx (t * Real.cos θ) (t * Real.sin θ)
  have hrot : ‖Real.cos θ • u1 + Real.sin θ • u2‖ ^ 2 +
      ‖(-Real.sin θ) • u1 + Real.cos θ • u2‖ ^ 2 = ‖u1‖ ^ 2 + ‖u2‖ ^ 2 := by
    simp_rw [euclidean_norm_sq_eq_sum_re_im, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (u1 r).re, sq_nonneg (u1 r).im, sq_nonneg (u2 r).re, sq_nonneg (u2 r).im]
  have hsum : ‖vtFlow F G α β x t θ‖ ^ 2 + ‖(-Real.sin θ) • u1 + Real.cos θ • u2‖ ^ 2 ≤ D ^ 2 := by
    change ‖Real.cos θ • u1 + Real.sin θ • u2‖ ^ 2 + _ ≤ _
    linarith
  constructor
  · have hsq : ‖vtFlow F G α β x t θ‖ ^ 2 ≤ D ^ 2 := by
      linarith [sq_nonneg ‖(-Real.sin θ) • u1 + Real.cos θ • u2‖]
    nlinarith [norm_nonneg (vtFlow F G α β x t θ)]
  · intro ht
    have hvθ : vθFlow F G α β x t θ = t • ((-Real.sin θ) • u1 + Real.cos θ • u2) := by
      apply PiLp.ext; intro r
      simp only [vθFlow, u1, u2, PiLp.add_apply, PiLp.smul_apply, Complex.real_smul]
      push_cast; ring
    rw [hvθ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hcancel : t⁻¹ ^ 2 * (t ^ 2 * ‖(-Real.sin θ) • u1 + Real.cos θ • u2‖ ^ 2) =
        ‖(-Real.sin θ) • u1 + Real.cos θ • u2‖ ^ 2 := by
      field_simp [ht]
    rw [hcancel]
    exact hsum

/-- Norm bound on `mtFlow`: `‖m'(t)‖ ≤ D`. -/
lemma norm_mtFlow_le {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (D : ℝ) (hD : 0 ≤ D)
    (hx : ‖x‖ = 1)
    (hJ : ∀ w : EuclideanSpace ℂ (Fin n),
      let E := F.1 * Matrix.diagonal α * F.1ᴴ - G.1 * Matrix.diagonal β * G.1ᴴ
      ‖toEuclideanLin E w‖ ^ 2 + ‖toEuclideanLin Eᴴ w‖ ^ 2 ≤ 2 * D ^ 2 * ‖w‖ ^ 2)
    (t : ℝ) :
    ‖mtFlow F G α β x t‖ ≤ D := by
  unfold mtFlow
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have h1 : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), vtFlow F G α β x t θ‖ ≤
      ∫ _ in (0 : ℝ)..(2 * Real.pi), D := by
    calc _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖vtFlow F G α β x t θ‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by positivity)
      _ ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), D :=
          intervalIntegral.integral_mono_on (by positivity)
            ((continuous_vtFlow_θ F G α β x t).norm.intervalIntegrable 0 (2 * Real.pi))
            intervalIntegrable_const
            (fun θ _ => (pointwise_polar_deriv_energy F G α β x D hD hx hJ t θ).1)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
  calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * D) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = D := by field_simp [Real.pi_pos.ne']

/-- Inequality (2): polar Wirtinger energy bound on circles for `t > 0`:
    `(2π)⁻¹ ∫ ‖∂_t v(t, θ)‖² dθ + t⁻² (2π)⁻¹ ∫ ‖h(t, θ)‖² dθ ≤ D²`. -/
theorem polar_energy_unitaryFlow {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (D : ℝ) (hD : 0 ≤ D)
    (hx : ‖x‖ = 1)
    (hJ : ∀ w : EuclideanSpace ℂ (Fin n),
      let E := F.1 * Matrix.diagonal α * F.1ᴴ - G.1 * Matrix.diagonal β * G.1ᴴ
      ‖toEuclideanLin E w‖ ^ 2 + ‖toEuclideanLin Eᴴ w‖ ^ 2 ≤ 2 * D ^ 2 * ‖w‖ ^ 2)
    {t : ℝ} (ht : 0 < t) :
    ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖vtFlow F G α β x t θ‖ ^ 2) +
    t⁻¹ ^ 2 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖hFlow F G α β x t θ‖ ^ 2) ≤ D ^ 2 := by
  have hv_cont := continuous_vFlow_θ F G α β x t
  have hvt_cont := continuous_vtFlow_θ F G α β x t
  have hvθ_cont := continuous_vθFlow_θ F G α β x t
  have hh_cont := continuous_hFlow_θ F G α β x t
  have hwirt : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖hFlow F G α β x t θ‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖vθFlow F G α β x t θ‖ ^ 2 := by
    simp_rw [euclidean_norm_sq_eq_sum]
    rw [intervalIntegral.integral_finsetSum (fun r _ =>
          ((show Continuous (fun θ => ‖hFlow F G α β x t θ r‖ ^ 2) from
            ((evalCoord r).continuous.comp hh_cont).norm.pow 2).intervalIntegrable 0 (2 * Real.pi))),
        intervalIntegral.integral_finsetSum (fun r _ =>
          ((show Continuous (fun θ => ‖vθFlow F G α β x t θ r‖ ^ 2) from
            ((evalCoord r).continuous.comp hvθ_cont).norm.pow 2).intervalIntegrable 0 (2 * Real.pi))),
        Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hd_r : ∀ θ : ℝ, HasDerivAt (fun φ => vFlow F G α β x t φ r) (vθFlow F G α β x t θ r) θ :=
      fun θ => (evalCoord r).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_vFlow_θ F G α β x t θ)
    have hper_r : vFlow F G α β x t (2 * Real.pi) r = vFlow F G α β x t 0 r := by
      simp [vFlow, Real.cos_two_pi, Real.sin_two_pi]
    have hw := circle_wirtinger_complex hd_r ((evalCoord r).continuous.comp hvθ_cont) hper_r
    have hμ_eq : mFlow F G α β x t r =
        (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), vFlow F G α β x t θ r := by
      simp only [mFlow, PiLp.smul_apply, Complex.real_smul, Complex.ofReal_inv,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      rw [intervalIntegral_coord (hv_cont.intervalIntegrable 0 (2 * Real.pi)) r]
    have hsub : ∀ θ : ℝ, hFlow F G α β x t θ r =
        vFlow F G α β x t θ r -
        (2 * Real.pi : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), vFlow F G α β x t φ r := fun θ => by
      simp only [hFlow, PiLp.sub_apply, hμ_eq]
    simp_rw [hsub]
    exact hw
  have hpt : ∀ θ : ℝ, ‖vtFlow F G α β x t θ‖ ^ 2 + t⁻¹ ^ 2 * ‖vθFlow F G α β x t θ‖ ^ 2 ≤ D ^ 2 :=
    fun θ => (pointwise_polar_deriv_energy F G α β x D hD hx hJ t θ).2 ht.ne'
  have hi1 : IntervalIntegrable (fun θ => ‖vtFlow F G α β x t θ‖ ^ 2) volume 0 (2 * Real.pi) :=
    (show Continuous (fun θ => ‖vtFlow F G α β x t θ‖ ^ 2) from hvt_cont.norm.pow 2).intervalIntegrable 0 (2 * Real.pi)
  have hi2 : IntervalIntegrable (fun θ => t⁻¹ ^ 2 * ‖vθFlow F G α β x t θ‖ ^ 2) volume 0 (2 * Real.pi) :=
    (show Continuous (fun θ => t⁻¹ ^ 2 * ‖vθFlow F G α β x t θ‖ ^ 2) from
      continuous_const.mul (hvθ_cont.norm.pow 2)).intervalIntegrable 0 (2 * Real.pi)
  have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (‖vtFlow F G α β x t θ‖ ^ 2 + t⁻¹ ^ 2 * ‖vθFlow F G α β x t θ‖ ^ 2) ≤
      ∫ _ in (0 : ℝ)..(2 * Real.pi), D ^ 2 :=
    intervalIntegral.integral_mono_on (by positivity) (hi1.add hi2) intervalIntegrable_const
      (fun θ _ => hpt θ)
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
  have havg_le : ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖vtFlow F G α β x t θ‖ ^ 2) +
      t⁻¹ ^ 2 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖vθFlow F G α β x t θ‖ ^ 2) ≤
      D ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)
    have hR : (2 * Real.pi)⁻¹ * (2 * Real.pi * D ^ 2) = D ^ 2 := by
      field_simp [Real.pi_pos.ne']
    nlinarith [hR]
  have hmul_wirt : t⁻¹ ^ 2 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖hFlow F G α β x t θ‖ ^ 2) ≤
      t⁻¹ ^ 2 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖vθFlow F G α β x t θ‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hwirt (sq_nonneg _)
  linarith

/-- Pointwise radial Lipschitz bound on `vFlow` (for fixed `θ`): `‖v(s, θ) - v(t, θ)‖ ≤ D |s - t|`. -/
lemma norm_vFlow_sub_le {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (D : ℝ) (hD : 0 ≤ D)
    (hx : ‖x‖ = 1)
    (hJ : ∀ w : EuclideanSpace ℂ (Fin n),
      let E := F.1 * Matrix.diagonal α * F.1ᴴ - G.1 * Matrix.diagonal β * G.1ᴴ
      ‖toEuclideanLin E w‖ ^ 2 + ‖toEuclideanLin Eᴴ w‖ ^ 2 ≤ 2 * D ^ 2 * ‖w‖ ^ 2)
    (s t θ : ℝ) :
    ‖vFlow F G α β x s θ - vFlow F G α β x t θ‖ ≤ D * |s - t| := by
  have h1 : ∀ a b : ℝ, a ≤ b → ‖vFlow F G α β x b θ - vFlow F G α β x a θ‖ ≤ D * (b - a) := by
    intro a b hab
    have hvt_c := continuous_vtFlow_t F G α β x θ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hasDerivAt_vFlow_t F G α β x u θ) (hvt_c.intervalIntegrable a b)
    rw [← hftc]
    calc ‖∫ u in a..b, vtFlow F G α β x u θ‖
        ≤ ∫ u in a..b, ‖vtFlow F G α β x u θ‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ _ in a..b, D :=
          intervalIntegral.integral_mono_on hab (hvt_c.norm.intervalIntegrable a b)
            intervalIntegrable_const (fun u _ => (pointwise_polar_deriv_energy F G α β x D hD hx hJ u θ).1)
      _ = D * (b - a) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rcases le_total t s with hts | hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
    exact h1 t s hts
  · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    exact h1 s t hst

/-- Radial Lipschitz bound on the circle mean `mFlow`: `‖m(s) - m(t)‖ ≤ D |s - t|`. -/
theorem norm_mFlow_sub_le {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (D : ℝ) (hD : 0 ≤ D)
    (hx : ‖x‖ = 1)
    (hJ : ∀ w : EuclideanSpace ℂ (Fin n),
      let E := F.1 * Matrix.diagonal α * F.1ᴴ - G.1 * Matrix.diagonal β * G.1ᴴ
      ‖toEuclideanLin E w‖ ^ 2 + ‖toEuclideanLin Eᴴ w‖ ^ 2 ≤ 2 * D ^ 2 * ‖w‖ ^ 2)
    (s t : ℝ) :
    ‖mFlow F G α β x s - mFlow F G α β x t‖ ≤ D * |s - t| := by
  unfold mFlow
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hs_c := continuous_vFlow_θ F G α β x s
  have ht_c := continuous_vFlow_θ F G α β x t
  rw [← intervalIntegral.integral_sub (hs_c.intervalIntegrable 0 (2 * Real.pi))
        (ht_c.intervalIntegrable 0 (2 * Real.pi))]
  have h1 : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), (vFlow F G α β x s θ - vFlow F G α β x t θ)‖ ≤
      ∫ _ in (0 : ℝ)..(2 * Real.pi), D * |s - t| := by
    calc _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖vFlow F G α β x s θ - vFlow F G α β x t θ‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by positivity)
      _ ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), D * |s - t| :=
          intervalIntegral.integral_mono_on (by positivity)
            ((show Continuous (fun θ => ‖vFlow F G α β x s θ - vFlow F G α β x t θ‖) from
              (hs_c.sub ht_c).norm).intervalIntegrable 0 (2 * Real.pi))
            intervalIntegrable_const (fun θ _ => norm_vFlow_sub_le F G α β x D hD hx hJ s t θ)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
  calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (D * |s - t|)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = D * |s - t| := by field_simp [Real.pi_pos.ne']

/-! ## Section 3: Cell averages, Fubini commutativity, and cell norm bounds (3) -/

/-- Cell average of `vFlow` over cell `i` of width `b`: `∫_0^1 v(b(i + s), θ) ds`. -/
noncomputable def vCell {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (b : ℝ) (i : ℕ) (θ : ℝ) : EuclideanSpace ℂ (Fin n) :=
  ∫ s in (0 : ℝ)..1, vFlow F G α β x (b * ((i : ℝ) + s)) θ

/-- Cell average of `mFlow` over cell `i` of width `b`: `∫_0^1 m(b(i + s)) ds`. -/
noncomputable def mCell {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (b : ℝ) (i : ℕ) : EuclideanSpace ℂ (Fin n) :=
  ∫ s in (0 : ℝ)..1, mFlow F G α β x (b * ((i : ℝ) + s))

/-- Cell average of `hFlow`: `h_i(θ) = v_i(θ) - m_i`. -/
noncomputable def hCell {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (b : ℝ) (i : ℕ) (θ : ℝ) : EuclideanSpace ℂ (Fin n) :=
  vCell F G α β x b i θ - mCell F G α β x b i

lemma continuous_vCell {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (b : ℝ) (i : ℕ) :
    Continuous (vCell F G α β x b i) := by
  unfold vCell
  have h2 : Continuous (fun p : ℝ × ℝ => vFlow F G α β x (b * ((i : ℝ) + p.2)) p.1) :=
    Continuous.comp (g := fun q : ℝ × ℝ => vFlow F G α β x (b * ((i : ℝ) + q.1)) q.2)
      (f := fun p : ℝ × ℝ => (p.2, p.1))
      (continuous_vFlow_cell_pair F G α β x b i)
      (continuous_snd.prodMk continuous_fst)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 0 1

lemma continuous_hCell {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (b : ℝ) (i : ℕ) :
    Continuous (hCell F G α β x b i) :=
  (continuous_vCell F G α β x b i).sub continuous_const

/-- `mCell` equals the normalized interval average `b⁻¹ ∫_{i b}^{(i+1) b} m(t) dt`. -/
lemma mCell_eq_interval_avg {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) {b : ℝ} (hb : 0 < b) (i : ℕ) :
    mCell F G α β x b i =
      b⁻¹ • ∫ t in ((i : ℝ) * b)..(((i : ℝ) + 1) * b), mFlow F G α β x t := by
  unfold mCell
  have hcomp := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
    (c := b) (d := (i : ℝ) * b) (f := mFlow F G α β x) hb.ne'
  have heq : (fun s : ℝ => mFlow F G α β x (b * ((i : ℝ) + s))) =
      (fun s : ℝ => mFlow F G α β x (b * s + (i : ℝ) * b)) := by
    funext s; exact congrArg (mFlow F G α β x) (by ring)
  rw [heq, hcomp]
  have h1 : b * 0 + (i : ℝ) * b = (i : ℝ) * b := by ring
  have h2 : b * 1 + (i : ℝ) * b = ((i : ℝ) + 1) * b := by ring
  rw [h1, h2]

/-- `mCell i` is the circle mean of `vCell i`. -/
lemma circle_mean_vCell {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (b : ℝ) (i : ℕ) :
    (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), vCell F G α β x b i θ =
      mCell F G α β x b i := by
  apply PiLp.ext; intro r
  apply Complex.ext
  · have hL := intervalIntegral_coord_re ((continuous_vCell F G α β x b i).intervalIntegrable 0 (2 * Real.pi)) r
    have hR := intervalIntegral_coord_re ((continuous_mFlow_cell_s F G α β x b i).intervalIntegrable 0 1) r
    have hLHS : (((2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), vCell F G α β x b i θ) r).re =
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (vCell F G α β x b i θ r).re := by
      simp only [PiLp.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rw [hL]
    have hRHS : (mCell F G α β x b i r).re =
        ∫ s in (0 : ℝ)..1, (mFlow F G α β x (b * ((i : ℝ) + s)) r).re := by
      unfold mCell; exact hR
    rw [hLHS, hRHS]
    have hcont : Continuous (Function.uncurry fun s θ : ℝ => (vFlow F G α β x (b * ((i : ℝ) + s)) θ r).re) :=
      Complex.continuous_re.comp ((evalCoord r).continuous.comp (continuous_vFlow_cell_pair F G α β x b i))
    have hinner1 : ∀ θ : ℝ, (vCell F G α β x b i θ r).re =
        ∫ s in (0 : ℝ)..1, (vFlow F G α β x (b * ((i : ℝ) + s)) θ r).re := fun θ =>
      intervalIntegral_coord_re ((continuous_vFlow_cell_s F G α β x b i θ).intervalIntegrable 0 1) r
    have hinner2 : ∀ s : ℝ, (mFlow F G α β x (b * ((i : ℝ) + s)) r).re =
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (vFlow F G α β x (b * ((i : ℝ) + s)) θ r).re := fun s => by
      simp only [mFlow, PiLp.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rw [intervalIntegral_coord_re ((continuous_vFlow_θ F G α β x (b * ((i : ℝ) + s))).intervalIntegrable 0 (2 * Real.pi)) r]
    simp_rw [hinner1, hinner2]
    rw [intervalIntegral.integral_const_mul]
    exact congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral_swap_continuous
      (F := fun s θ : ℝ => (vFlow F G α β x (b * ((i : ℝ) + s)) θ r).re) hcont 0 1 0 (2 * Real.pi)).symm
  · have hL := intervalIntegral_coord_im ((continuous_vCell F G α β x b i).intervalIntegrable 0 (2 * Real.pi)) r
    have hR := intervalIntegral_coord_im ((continuous_mFlow_cell_s F G α β x b i).intervalIntegrable 0 1) r
    have hLHS : (((2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), vCell F G α β x b i θ) r).im =
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (vCell F G α β x b i θ r).im := by
      simp only [PiLp.smul_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      rw [hL]
    have hRHS : (mCell F G α β x b i r).im =
        ∫ s in (0 : ℝ)..1, (mFlow F G α β x (b * ((i : ℝ) + s)) r).im := by
      unfold mCell; exact hR
    rw [hLHS, hRHS]
    have hcont : Continuous (Function.uncurry fun s θ : ℝ => (vFlow F G α β x (b * ((i : ℝ) + s)) θ r).im) :=
      Complex.continuous_im.comp ((evalCoord r).continuous.comp (continuous_vFlow_cell_pair F G α β x b i))
    have hinner1 : ∀ θ : ℝ, (vCell F G α β x b i θ r).im =
        ∫ s in (0 : ℝ)..1, (vFlow F G α β x (b * ((i : ℝ) + s)) θ r).im := fun θ =>
      intervalIntegral_coord_im ((continuous_vFlow_cell_s F G α β x b i θ).intervalIntegrable 0 1) r
    have hinner2 : ∀ s : ℝ, (mFlow F G α β x (b * ((i : ℝ) + s)) r).im =
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (vFlow F G α β x (b * ((i : ℝ) + s)) θ r).im := fun s => by
      simp only [mFlow, PiLp.smul_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      rw [intervalIntegral_coord_im ((continuous_vFlow_θ F G α β x (b * ((i : ℝ) + s))).intervalIntegrable 0 (2 * Real.pi)) r]
    simp_rw [hinner1, hinner2]
    rw [intervalIntegral.integral_const_mul]
    exact congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral_swap_continuous
      (F := fun s θ : ℝ => (vFlow F G α β x (b * ((i : ℝ) + s)) θ r).im) hcont 0 1 0 (2 * Real.pi)).symm

/-- `hCell i θ` equals the cell average `∫_0^1 hFlow (b(i + s)) θ ds`. -/
lemma hCell_eq_integral {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (b : ℝ) (i : ℕ) (θ : ℝ) :
    hCell F G α β x b i θ = ∫ s in (0 : ℝ)..1, hFlow F G α β x (b * ((i : ℝ) + s)) θ := by
  unfold hCell vCell mCell hFlow
  exact (intervalIntegral.integral_sub
    ((continuous_vFlow_cell_s F G α β x b i θ).intervalIntegrable 0 1)
    ((continuous_mFlow_cell_s F G α β x b i).intervalIntegrable 0 1)).symm

/-- Symmetrization identity for real functions on `[0, 1]`:
    `∫_0^1 ∫_0^1 (g s - g t)² ds dt = 2 ∫_0^1 g(t)² dt - 2 (∫_0^1 g(t) dt)²`. -/
private lemma symmetrization_sq_real {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, (g s - g t) ^ 2 =
      2 * (∫ t in (0 : ℝ)..1, (g t) ^ 2) - 2 * (∫ t in (0 : ℝ)..1, g t) ^ 2 := by
  have hg2 : IntervalIntegrable (fun t => (g t) ^ 2) volume 0 1 :=
    (show Continuous (fun t => (g t) ^ 2) from hg.pow 2).intervalIntegrable 0 1
  have h1 : ∀ s : ℝ, ∫ t in (0 : ℝ)..1, (g s - g t) ^ 2 =
      (g s) ^ 2 - 2 * g s * (∫ t in (0 : ℝ)..1, g t) + ∫ t in (0 : ℝ)..1, (g t) ^ 2 := by
    intro s
    have hexp : ∀ t : ℝ, (g s - g t) ^ 2 = (g s) ^ 2 - (2 * g s) * g t + (g t) ^ 2 := fun t => by ring
    simp_rw [hexp]
    have hmid : IntervalIntegrable (fun t => (2 * g s) * g t) volume 0 1 :=
      (show Continuous (fun t => (2 * g s) * g t) from continuous_const.mul hg).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add (intervalIntegrable_const.sub hmid) hg2,
        intervalIntegral.integral_sub intervalIntegrable_const hmid,
        intervalIntegral.integral_const, sub_zero, one_smul,
        intervalIntegral.integral_const_mul]
  simp_rw [h1]
  have hmid2 : IntervalIntegrable (fun s => 2 * g s * ∫ t in (0 : ℝ)..1, g t) volume 0 1 :=
    (show Continuous (fun s => 2 * g s * ∫ t in (0 : ℝ)..1, g t) from
      (continuous_const.mul hg).mul continuous_const).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hg2.sub hmid2) intervalIntegrable_const,
      intervalIntegral.integral_sub hg2 hmid2,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, one_smul]
  ring

/-- Double integral `∫_0^1 ∫_0^1 (s - t)² ds dt = 1/6`. -/
private lemma integral_sub_sq_unit :
    ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, (s - t) ^ 2 = 1 / 6 := by
  have hinner : ∀ s : ℝ, ∫ t in (0 : ℝ)..1, (s - t) ^ 2 = s ^ 2 - s + 1 / 3 := by
    intro s
    let F : ℝ → ℝ := fun t => s ^ 2 * t - s * t ^ 2 + t ^ 3 / 3
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((s - t) ^ 2) t := fun t _ => by
      have h := (((hasDerivAt_id t).const_mul (s ^ 2)).sub
        ((hasDerivAt_pow 2 t).const_mul s)).add ((hasDerivAt_pow 3 t).div_const 3)
      refine h.congr_fn_deriv (fun y => by simp [F]) ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((show Continuous (fun t : ℝ => (s - t) ^ 2) from
        (continuous_const.sub continuous_id).pow 2).intervalIntegrable 0 1)]
    simp [F]
  simp_rw [hinner]
  let G : ℝ → ℝ := fun s => s ^ 3 / 3 - s ^ 2 / 2 + s / 3
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt G (s ^ 2 - s + 1 / 3) s := fun s _ => by
    have h := (((hasDerivAt_pow 3 s).div_const 3).sub ((hasDerivAt_pow 2 s).div_const 2)).add
      ((hasDerivAt_id s).div_const 3)
    refine h.congr_fn_deriv (fun y => by simp [G]) ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((show Continuous (fun s : ℝ => s ^ 2 - s + 1 / 3) from
      ((continuous_id.pow 2).sub continuous_id).add continuous_const).intervalIntegrable 0 1)]
  simp [G]; norm_num

/-- Inequality (3): cell norm bounds `1 - D² b² / 12 ≤ (2π)⁻¹ ∫ ‖v_i(θ)‖² dθ ≤ 1`. -/
theorem cell_norm_bounds {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (D b : ℝ) (hD : 0 ≤ D) (hb : 0 < b)
    (hx : ‖x‖ = 1)
    (hJ : ∀ w : EuclideanSpace ℂ (Fin n),
      let E := F.1 * Matrix.diagonal α * F.1ᴴ - G.1 * Matrix.diagonal β * G.1ᴴ
      ‖toEuclideanLin E w‖ ^ 2 + ‖toEuclideanLin Eᴴ w‖ ^ 2 ≤ 2 * D ^ 2 * ‖w‖ ^ 2)
    (i : ℕ) :
    1 - D ^ 2 * b ^ 2 / 12 ≤
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖vCell F G α β x b i θ‖ ^ 2 ∧
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖vCell F G α β x b i θ‖ ^ 2 ≤ 1 := by
  have hpt : ∀ θ : ℝ, 1 - D ^ 2 * b ^ 2 / 12 ≤ ‖vCell F G α β x b i θ‖ ^ 2 ∧
      ‖vCell F G α β x b i θ‖ ^ 2 ≤ 1 := by
    intro θ
    let γ : ℝ → EuclideanSpace ℂ (Fin n) := fun s => vFlow F G α β x (b * ((i : ℝ) + s)) θ
    have hγ_c : Continuous γ := continuous_vFlow_cell_s F G α β x b i θ
    have hγ_norm : ∀ s : ℝ, ‖γ s‖ = 1 := fun s => by rw [norm_vFlow, hx]
    have hup : ‖vCell F G α β x b i θ‖ ≤ 1 := by
      change ‖∫ s in (0 : ℝ)..1, γ s‖ ≤ 1
      calc ‖∫ s in (0 : ℝ)..1, γ s‖
          ≤ ∫ s in (0 : ℝ)..1, ‖γ s‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by congr 1; ext s; exact hγ_norm s
        _ = 1 := by simp
    have hsym : ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖γ s - γ t‖ ^ 2 =
        2 * (1 - ‖vCell F G α β x b i θ‖ ^ 2) := by
      have hre_c : ∀ r : Fin n, Continuous (fun s => (γ s r).re) := fun r =>
        Complex.continuous_re.comp ((evalCoord r).continuous.comp hγ_c)
      have him_c : ∀ r : Fin n, Continuous (fun s => (γ s r).im) := fun r =>
        Complex.continuous_im.comp ((evalCoord r).continuous.comp hγ_c)
      have hdiff_eq : ∀ s t : ℝ, ‖γ s - γ t‖ ^ 2 =
          ∑ r : Fin n, (((γ s r).re - (γ t r).re) ^ 2 + ((γ s r).im - (γ t r).im) ^ 2) := fun s t => by
        rw [euclidean_norm_sq_eq_sum_re_im]
        refine Finset.sum_congr rfl fun r _ => by simp [PiLp.sub_apply]
      simp_rw [hdiff_eq]
      have hinner_sum : ∀ s : ℝ, ∫ t in (0 : ℝ)..1,
          ∑ r : Fin n, (((γ s r).re - (γ t r).re) ^ 2 + ((γ s r).im - (γ t r).im) ^ 2) =
          ∑ r : Fin n, ((∫ t in (0 : ℝ)..1, ((γ s r).re - (γ t r).re) ^ 2) +
            (∫ t in (0 : ℝ)..1, ((γ s r).im - (γ t r).im) ^ 2)) := fun s => by
        rw [intervalIntegral.integral_finsetSum (fun r _ =>
          (show Continuous (fun t => ((γ s r).re - (γ t r).re) ^ 2 + ((γ s r).im - (γ t r).im) ^ 2) from
            ((continuous_const.sub (hre_c r)).pow 2).add
            ((continuous_const.sub (him_c r)).pow 2)).intervalIntegrable 0 1)]
        refine Finset.sum_congr rfl fun r _ =>
          intervalIntegral.integral_add
            ((show Continuous (fun t => ((γ s r).re - (γ t r).re) ^ 2) from
              (continuous_const.sub (hre_c r)).pow 2).intervalIntegrable 0 1)
            ((show Continuous (fun t => ((γ s r).im - (γ t r).im) ^ 2) from
              (continuous_const.sub (him_c r)).pow 2).intervalIntegrable 0 1)
      simp_rw [hinner_sum]
      have hcont_in_re : ∀ r : Fin n, Continuous (fun s => ∫ t in (0 : ℝ)..1, ((γ s r).re - (γ t r).re) ^ 2) := fun r =>
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          ((show Continuous (fun p : ℝ × ℝ => ((γ p.1 r).re - (γ p.2 r).re) ^ 2) from
            (((hre_c r).comp continuous_fst).sub ((hre_c r).comp continuous_snd)).pow 2)) 0 1
      have hcont_in_im : ∀ r : Fin n, Continuous (fun s => ∫ t in (0 : ℝ)..1, ((γ s r).im - (γ t r).im) ^ 2) := fun r =>
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          ((show Continuous (fun p : ℝ × ℝ => ((γ p.1 r).im - (γ p.2 r).im) ^ 2) from
            (((him_c r).comp continuous_fst).sub ((him_c r).comp continuous_snd)).pow 2)) 0 1
      rw [intervalIntegral.integral_finsetSum (fun r _ =>
        (show Continuous (fun s => (∫ t in (0 : ℝ)..1, ((γ s r).re - (γ t r).re) ^ 2) +
            (∫ t in (0 : ℝ)..1, ((γ s r).im - (γ t r).im) ^ 2)) from
          (hcont_in_re r).add (hcont_in_im r)).intervalIntegrable 0 1)]
      have hsum_r : ∑ r : Fin n, ∫ s in (0 : ℝ)..1,
          ((∫ t in (0 : ℝ)..1, ((γ s r).re - (γ t r).re) ^ 2) +
           (∫ t in (0 : ℝ)..1, ((γ s r).im - (γ t r).im) ^ 2)) =
          ∑ r : Fin n, (2 * (∫ t in (0 : ℝ)..1, ((γ t r).re ^ 2 + (γ t r).im ^ 2)) -
            2 * (((vCell F G α β x b i θ r).re) ^ 2 + ((vCell F G α β x b i θ r).im) ^ 2)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [intervalIntegral.integral_add ((hcont_in_re r).intervalIntegrable 0 1)
              ((hcont_in_im r).intervalIntegrable 0 1),
            symmetrization_sq_real (hre_c r), symmetrization_sq_real (him_c r),
            intervalIntegral.integral_add
              ((show Continuous (fun t => (γ t r).re ^ 2) from (hre_c r).pow 2).intervalIntegrable 0 1)
              ((show Continuous (fun t => (γ t r).im ^ 2) from (him_c r).pow 2).intervalIntegrable 0 1)]
        have hcr := intervalIntegral_coord_re (hγ_c.intervalIntegrable 0 1) r
        have hci := intervalIntegral_coord_im (hγ_c.intervalIntegrable 0 1) r
        change _ = 2 * _ - 2 * (((∫ s in (0 : ℝ)..1, γ s) r).re ^ 2 + ((∫ s in (0 : ℝ)..1, γ s) r).im ^ 2)
        rw [hcr, hci]; ring
      rw [hsum_r, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← intervalIntegral.integral_finsetSum (fun r _ =>
            (show Continuous (fun t => (γ t r).re ^ 2 + (γ t r).im ^ 2) from
              ((hre_c r).pow 2).add ((him_c r).pow 2)).intervalIntegrable 0 1)]
      have hnorm1 : ∫ t in (0 : ℝ)..1, ∑ r : Fin n, ((γ t r).re ^ 2 + (γ t r).im ^ 2) = 1 := by
        have : ∀ t : ℝ, ∑ r : Fin n, ((γ t r).re ^ 2 + (γ t r).im ^ 2) = 1 := fun t => by
          rw [← euclidean_norm_sq_eq_sum_re_im, hγ_norm t, one_pow]
        simp_rw [this]; simp
      rw [hnorm1, ← euclidean_norm_sq_eq_sum_re_im]
      ring
    have hdiff_le : ∀ s t : ℝ, ‖γ s - γ t‖ ^ 2 ≤ (D * b) ^ 2 * (s - t) ^ 2 := by
      intro s t
      have h1 := norm_vFlow_sub_le F G α β x D hD hx hJ (b * ((i : ℝ) + s)) (b * ((i : ℝ) + t)) θ
      have hsub : b * ((i : ℝ) + s) - b * ((i : ℝ) + t) = b * (s - t) := by ring
      rw [hsub, abs_mul, abs_of_pos hb] at h1
      have h2 : ‖γ s - γ t‖ ≤ (D * b) * |s - t| := by simpa [γ, mul_assoc] using h1
      have hnn : 0 ≤ (D * b) * |s - t| := mul_nonneg (mul_nonneg hD hb.le) (abs_nonneg _)
      calc ‖γ s - γ t‖ ^ 2 ≤ ((D * b) * |s - t|) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (γ s - γ t)]) h2
        _ = (D * b) ^ 2 * (s - t) ^ 2 := by rw [mul_pow, sq_abs]
    have hdbl_le : ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖γ s - γ t‖ ^ 2 ≤
        (D * b) ^ 2 * (1 / 6) := by
      calc ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖γ s - γ t‖ ^ 2
          ≤ ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, (D * b) ^ 2 * (s - t) ^ 2 := by
            refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ (fun s _ => ?_)
            · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
                (show Continuous (fun p : ℝ × ℝ => ‖γ p.1 - γ p.2‖ ^ 2) from
                  ((hγ_c.comp continuous_fst).sub (hγ_c.comp continuous_snd)).norm.pow 2) 0 1).intervalIntegrable 0 1
            · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
                (show Continuous (fun p : ℝ × ℝ => (D * b) ^ 2 * (p.1 - p.2) ^ 2) from
                  continuous_const.mul ((continuous_fst.sub continuous_snd).pow 2)) 0 1).intervalIntegrable 0 1
            · exact intervalIntegral.integral_mono_on zero_le_one
                ((show Continuous (fun t => ‖γ s - γ t‖ ^ 2) from
                  (continuous_const.sub hγ_c).norm.pow 2).intervalIntegrable 0 1)
                ((show Continuous (fun t => (D * b) ^ 2 * (s - t) ^ 2) from
                  continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).intervalIntegrable 0 1)
                (fun t _ => hdiff_le s t)
        _ = (D * b) ^ 2 * ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, (s - t) ^ 2 := by
            simp_rw [intervalIntegral.integral_const_mul]
        _ = (D * b) ^ 2 * (1 / 6) := by rw [integral_sub_sq_unit]
    constructor
    · nlinarith [hsym, hdbl_le]
    · nlinarith [norm_nonneg (vCell F G α β x b i θ)]
  have hvc : Continuous (fun θ => ‖vCell F G α β x b i θ‖ ^ 2) :=
    (continuous_vCell F G α β x b i).norm.pow 2
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  constructor
  · have h1 := intervalIntegral.integral_mono_on h2pi_pos.le (intervalIntegrable_const (μ := volume))
      (hvc.intervalIntegrable 0 (2 * Real.pi)) (fun θ _ => (hpt θ).1)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h2pi_pos.le)
    have hL : (2 * Real.pi)⁻¹ * (2 * Real.pi * (1 - D ^ 2 * b ^ 2 / 12)) =
        1 - D ^ 2 * b ^ 2 / 12 := by field_simp [Real.pi_pos.ne']
    linarith
  · have h1 := intervalIntegral.integral_mono_on h2pi_pos.le
      (hvc.intervalIntegrable 0 (2 * Real.pi)) (intervalIntegrable_const (μ := volume)) (fun θ _ => (hpt θ).2)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h2pi_pos.le)
    have hR : (2 * Real.pi)⁻¹ * (2 * Real.pi * 1) = 1 := by field_simp [Real.pi_pos.ne']
    linarith

/-! ## Section 4: Discrete energy inequality (4) -/

/-- Left endpoint weight `ℓ_i` on cell `I_i` (repeating `q_0` at `i = 0`). -/
def qEll {N : ℕ} (hN : 2 ≤ N) (q : Fin (N - 1) → ℝ) (i : Fin N) : ℝ :=
  if h : 0 < i.1 then q ⟨i.1 - 1, by omega⟩ else q ⟨0, by omega⟩

/-- Right endpoint weight `r_i` on cell `I_i` (repeating `q_{N-2}` at `i = N - 1`). -/
def qArr {N : ℕ} (hN : 2 ≤ N) (q : Fin (N - 1) → ℝ) (i : Fin N) : ℝ :=
  if h : i.1 + 1 < N then q ⟨i.1, by omega⟩ else q ⟨N - 2, by omega⟩

/-- Linearly interpolated weight on cell `i`: `(1 - s) ℓ_i + s r_i`. -/
def qCell {N : ℕ} (hN : 2 ≤ N) (q : Fin (N - 1) → ℝ) (i : Fin N) (s : ℝ) : ℝ :=
  (1 - s) * qEll hN q i + s * qArr hN q i

/-- Angular diagonal weight `A_i = ((6i² + 4i + 1)/(12 ℓ_i) + (6i² + 8i + 3)/(12 r_i))⁻¹`. -/
noncomputable def angularDiag {N : ℕ} (hN : 2 ≤ N) (q : Fin (N - 1) → ℝ) (i : Fin N) : ℝ :=
  ((6 * (i.1 : ℝ) ^ 2 + 4 * (i.1 : ℝ) + 1) / (12 * qEll hN q i) +
   (6 * (i.1 : ℝ) ^ 2 + 8 * (i.1 : ℝ) + 3) / (12 * qArr hN q i))⁻¹

/-- Total weight integral `L_q = ∑ q_j + (q_0 + q_{N-2}) / 2`. -/
noncomputable def totalWeightL {N : ℕ} (hN : 2 ≤ N) (q : Fin (N - 1) → ℝ) : ℝ :=
  (∑ j : Fin (N - 1), q j) + (q ⟨0, by omega⟩ + q ⟨N - 2, by omega⟩) / 2

lemma qEll_pos {N : ℕ} (hN : 2 ≤ N) {q : Fin (N - 1) → ℝ} (hq : ∀ j, 0 < q j) (i : Fin N) :
    0 < qEll hN q i := by
  unfold qEll; split_ifs <;> exact hq _

lemma qArr_pos {N : ℕ} (hN : 2 ≤ N) {q : Fin (N - 1) → ℝ} (hq : ∀ j, 0 < q j) (i : Fin N) :
    0 < qArr hN q i := by
  unfold qArr; split_ifs <;> exact hq _

lemma qCell_pos {N : ℕ} (hN : 2 ≤ N) {q : Fin (N - 1) → ℝ} (hq : ∀ j, 0 < q j)
    (i : Fin N) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < qCell hN q i s := by
  unfold qCell
  have h1 := qEll_pos hN hq i
  have h2 := qArr_pos hN hq i
  have hm : 0 < min (qEll hN q i) (qArr hN q i) := lt_min h1 h2
  have h1' : min (qEll hN q i) (qArr hN q i) ≤ qEll hN q i := min_le_left _ _
  have h2' : min (qEll hN q i) (qArr hN q i) ≤ qArr hN q i := min_le_right _ _
  nlinarith [hs.1, hs.2]

lemma angularDiag_pos {N : ℕ} (hN : 2 ≤ N) {q : Fin (N - 1) → ℝ} (hq : ∀ j, 0 < q j) (i : Fin N) :
    0 < angularDiag hN q i := by
  unfold angularDiag
  have h1 := qEll_pos hN hq i
  have h2 := qArr_pos hN hq i
  have hnum1 : 0 < 6 * (i.1 : ℝ) ^ 2 + 4 * (i.1 : ℝ) + 1 := by positivity
  have hnum2 : 0 < 6 * (i.1 : ℝ) ^ 2 + 8 * (i.1 : ℝ) + 3 := by positivity
  positivity

/-- Exact integral of `qCell` summed over all cells equals `totalWeightL`. -/
lemma sum_integral_qCell {N : ℕ} (hN : 2 ≤ N) (q : Fin (N - 1) → ℝ) :
    ∑ i : Fin N, ∫ s in (0 : ℝ)..1, qCell hN q i s = totalWeightL hN q := by
  have hint : ∀ i : Fin N, ∫ s in (0 : ℝ)..1, qCell hN q i s =
      (qEll hN q i + qArr hN q i) / 2 := by
    intro i
    let F : ℝ → ℝ := fun s => (s - s ^ 2 / 2) * qEll hN q i + (s ^ 2 / 2) * qArr hN q i
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt F (qCell hN q i s) s := fun s _ => by
      have h := (((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)).mul_const (qEll hN q i)).add
        (((hasDerivAt_pow 2 s).div_const 2).mul_const (qArr hN q i))
      refine h.congr_fn_deriv (fun y => by simp [F]) ?_
      unfold qCell; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((show Continuous (qCell hN q i) from
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)).intervalIntegrable 0 1)]
    simp [F]; ring
  simp_rw [hint, ← Finset.sum_div, Finset.sum_add_distrib]
  have hEll : ∑ i : Fin N, qEll hN q i = q ⟨0, by omega⟩ + ∑ j : Fin (N - 1), q j := by
    cases N with
    | zero => omega
    | succ M =>
      rw [Fin.sum_univ_succ]
      simp [qEll]
  have hArr : ∑ i : Fin N, qArr hN q i = (∑ j : Fin (N - 1), q j) + q ⟨N - 2, by omega⟩ := by
    cases N with
    | zero => omega
    | succ M =>
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hj : j.1 + 1 < M + 1 := Nat.succ_lt_succ j.2
        simp [qArr, hj]
      · simp [qArr]
  rw [hEll, hArr]
  unfold totalWeightL
  ring

/-- Integral Cauchy-Schwarz on `[a, b]` for continuous `w, f : ℝ → ℝ` with `w ≥ 0`:
    `(∫ w f)² ≤ (∫ w) * (∫ w f²)`. -/
private lemma sq_integral_mul_le {a b : ℝ} (hab : a ≤ b) {w f : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hw0 : ∀ t ∈ Icc a b, 0 ≤ w t) :
    (∫ t in a..b, w t * f t) ^ 2 ≤ (∫ t in a..b, w t) * (∫ t in a..b, w t * (f t) ^ 2) := by
  have hiw : IntervalIntegrable w volume a b :=
    (hw.mono (by rw [uIcc_of_le hab])).intervalIntegrable (μ := volume)
  have hiwf : IntervalIntegrable (fun t => w t * f t) volume a b :=
    ((hw.mul hf).mono (by rw [uIcc_of_le hab])).intervalIntegrable (μ := volume)
  have hiwf2 : IntervalIntegrable (fun t => w t * (f t) ^ 2) volume a b :=
    ((hw.mul (hf.pow 2)).mono (by rw [uIcc_of_le hab])).intervalIntegrable (μ := volume)
  have hquad : ∀ c : ℝ, 0 ≤ (∫ t in a..b, w t * (f t) ^ 2) +
      2 * c * (∫ t in a..b, w t * f t) + c ^ 2 * (∫ t in a..b, w t) := by
    intro c
    have hnn : 0 ≤ ∫ t in a..b, w t * (f t + c) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun t ht => mul_nonneg (hw0 t ht) (sq_nonneg _)
    have hexp : ∀ t : ℝ, w t * (f t + c) ^ 2 =
        w t * (f t) ^ 2 + (2 * c) * (w t * f t) + c ^ 2 * w t := fun t => by ring
    simp_rw [hexp] at hnn
    rw [intervalIntegral.integral_add (hiwf2.add (hiwf.const_mul (2 * c))) (hiw.const_mul (c ^ 2)),
        intervalIntegral.integral_add hiwf2 (hiwf.const_mul (2 * c)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  have hW_nn : 0 ≤ ∫ t in a..b, w t := intervalIntegral.integral_nonneg hab hw0
  by_cases hW0 : ∫ t in a..b, w t = 0
  · have hwf_le : ∀ c : ℝ, 0 ≤ (∫ t in a..b, w t * (f t) ^ 2) + 2 * c * (∫ t in a..b, w t * f t) := by
      intro c; have := hquad c; rw [hW0, mul_zero, add_zero] at this; exact this
    have hzero : ∫ t in a..b, w t * f t = 0 := by
      by_contra hne
      set S := ∫ t in a..b, w t * f t
      set Q := ∫ t in a..b, w t * (f t) ^ 2
      have hbad := hwf_le (-(Q + 1) / (2 * S))
      have hcalc : Q + 2 * (-(Q + 1) / (2 * S)) * S = -1 := by field_simp [hne]; ring
      linarith
    rw [hzero, hW0]; norm_num
  · have hWpos : 0 < ∫ t in a..b, w t := lt_of_le_of_ne hW_nn (Ne.symm hW0)
    set W := ∫ t in a..b, w t
    set B := ∫ t in a..b, w t * f t
    set Q := ∫ t in a..b, w t * (f t) ^ 2
    have hmin := hquad (-B / W)
    have hcalc : W * (Q + 2 * (-B / W) * B + (-B / W) ^ 2 * W) = W * Q - B ^ 2 := by
      field_simp [hWpos.ne']; ring
    have : 0 ≤ W * Q - B ^ 2 := by nlinarith [hmin, hcalc]
    linarith

/-- Triangle-hat integration by parts on adjacent cells `[a, a+b]` and `[a+b, a+2b]`:
    `∫_0^1 (γ(a+b+bs) - γ(a+bs)) ds = b ∫_0^1 s γ'(a+bs) ds + b ∫_0^1 (1-s) γ'(a+b+bs) ds`. -/
private lemma adjacent_cell_diff_eq_hat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {γ γ' : ℝ → E} {a b : ℝ}
    (hd : ∀ t, HasDerivAt γ (γ' t) t) (hγ'_c : Continuous γ') :
    (∫ s in (0 : ℝ)..1, γ (a + b + b * s)) - (∫ s in (0 : ℝ)..1, γ (a + b * s)) =
      b • (∫ s in (0 : ℝ)..1, s • γ' (a + b * s)) +
      b • (∫ s in (0 : ℝ)..1, (1 - s) • γ' (a + b + b * s)) := by
  have hγ_c : Continuous γ := Differentiable.continuous fun t => (hd t).differentiableAt
  have hL : ∫ s in (0 : ℝ)..1, (γ (a + b * s) + (b * s) • γ' (a + b * s)) = γ (a + b) := by
    let F : ℝ → E := fun s => s • γ (a + b * s)
    have hF : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt F (γ (a + b * s) + (b * s) • γ' (a + b * s)) s := by
      intro s _
      have harg : HasDerivAt (fun u : ℝ => a + b * u) b s :=
        ((hasDerivAt_const s a).add ((hasDerivAt_id s).const_mul b)).congr_fn_deriv
          (fun _ => rfl) (by ring)
      have hcomp : HasDerivAt (fun u => γ (a + b * u)) (b • γ' (a + b * s)) s :=
        (hd (a + b * s)).scomp s harg
      have hprod := (hasDerivAt_id s).smul hcomp
      refine hprod.congr_fn_deriv (fun y => by simp [F]) ?_
      simp only [one_smul, id_eq, smul_smul]; rw [mul_comm, add_comm]
    have hcont : Continuous (fun s => γ (a + b * s) + (b * s) • γ' (a + b * s)) :=
      (hγ_c.comp (continuous_const.add (continuous_const.mul continuous_id))).add
        ((continuous_const.mul continuous_id).smul
          (hγ'_c.comp (continuous_const.add (continuous_const.mul continuous_id))))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 1)]
    simp [F]
  have hR : ∫ s in (0 : ℝ)..1, (-γ (a + b + b * s) + (b * (1 - s)) • γ' (a + b + b * s)) =
      -γ (a + b) := by
    let G : ℝ → E := fun s => (1 - s) • γ (a + b + b * s)
    have hG : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt G (-γ (a + b + b * s) + (b * (1 - s)) • γ' (a + b + b * s)) s := by
      intro s _
      have harg : HasDerivAt (fun u : ℝ => a + b + b * u) b s :=
        ((hasDerivAt_const s (a + b)).add ((hasDerivAt_id s).const_mul b)).congr_fn_deriv
          (fun _ => rfl) (by ring)
      have hcomp : HasDerivAt (fun u => γ (a + b + b * u)) (b • γ' (a + b + b * s)) s :=
        (hd (a + b + b * s)).scomp s harg
      have h1s : HasDerivAt (fun u : ℝ => 1 - u) (-1) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_fn_deriv (fun _ => rfl) (by ring)
      have hprod := h1s.smul hcomp
      refine hprod.congr_fn_deriv (fun y => by simp [G]) ?_
      simp only [neg_smul, one_smul, smul_smul]; rw [mul_comm b (1 - s), add_comm]
    have hcont : Continuous (fun s => -γ (a + b + b * s) + (b * (1 - s)) • γ' (a + b + b * s)) :=
      (hγ_c.comp (continuous_const.add (continuous_const.mul continuous_id))).neg.add
        ((continuous_const.mul (continuous_const.sub continuous_id)).smul
          (hγ'_c.comp (continuous_const.add (continuous_const.mul continuous_id))))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.intervalIntegrable 0 1)]
    simp [G]
  have hi1 : IntervalIntegrable (fun s => γ (a + b * s)) volume 0 1 :=
    (hγ_c.comp (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun s => (b * s) • γ' (a + b * s)) volume 0 1 :=
    ((continuous_const.mul continuous_id).smul
      (hγ'_c.comp (continuous_const.add (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun s => -γ (a + b + b * s)) volume 0 1 :=
    (hγ_c.comp (continuous_const.add (continuous_const.mul continuous_id))).neg.intervalIntegrable 0 1
  have hi4 : IntervalIntegrable (fun s => (b * (1 - s)) • γ' (a + b + b * s)) volume 0 1 :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).smul
      (hγ'_c.comp (continuous_const.add (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hi1 hi2] at hL
  rw [intervalIntegral.integral_add hi3 hi4, intervalIntegral.integral_neg] at hR
  have hs1 : ∫ s in (0 : ℝ)..1, (b * s) • γ' (a + b * s) =
      b • ∫ s in (0 : ℝ)..1, s • γ' (a + b * s) := by
    simp_rw [mul_smul]; exact intervalIntegral.integral_smul b _
  have hs2 : ∫ s in (0 : ℝ)..1, (b * (1 - s)) • γ' (a + b + b * s) =
      b • ∫ s in (0 : ℝ)..1, (1 - s) • γ' (a + b + b * s) := by
    simp_rw [mul_smul]; exact intervalIntegral.integral_smul b _
  rw [hs1] at hL
  rw [hs2] at hR
  have hL' : b • ∫ s in (0 : ℝ)..1, s • γ' (a + b * s) =
      γ (a + b) - ∫ s in (0 : ℝ)..1, γ (a + b * s) := eq_sub_of_add_eq' hL
  have hR' : b • ∫ s in (0 : ℝ)..1, (1 - s) • γ' (a + b + b * s) =
      (∫ s in (0 : ℝ)..1, γ (a + b + b * s)) - γ (a + b) := by
    have hsub := eq_sub_of_add_eq' hR
    rw [hsub, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  rw [hL', hR']; abel

/-- Squared difference of adjacent cell means bounded by weighted radial derivative energy. -/
private lemma norm_sq_vCell_diff_le {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) {b : ℝ} (hb : 0 < b) (j : ℕ) (θ : ℝ) :
    ‖vCell F G α β x b (j + 1) θ - vCell F G α β x b j θ‖ ^ 2 ≤
      b ^ 2 * ((∫ s in (0 : ℝ)..1, s * ‖vtFlow F G α β x (b * ((j : ℝ) + s)) θ‖ ^ 2) +
               (∫ s in (0 : ℝ)..1, (1 - s) * ‖vtFlow F G α β x (b * (((j + 1 : ℕ) : ℝ) + s)) θ‖ ^ 2)) := by
  have hvt_c := continuous_vtFlow_t F G α β x θ
  have hhat := adjacent_cell_diff_eq_hat (a := b * (j : ℝ)) (b := b)
    (fun t => hasDerivAt_vFlow_t F G α β x t θ) hvt_c
  have hLHS : vCell F G α β x b (j + 1) θ - vCell F G α β x b j θ =
      (∫ s in (0 : ℝ)..1, vFlow F G α β x (b * (j : ℝ) + b + b * s) θ) -
      (∫ s in (0 : ℝ)..1, vFlow F G α β x (b * (j : ℝ) + b * s) θ) := by
    unfold vCell
    refine congr_arg₂ (· - ·)
      (intervalIntegral.integral_congr fun s _ => congrArg (fun t => vFlow F G α β x t θ) (by push_cast; ring))
      (intervalIntegral.integral_congr fun s _ => congrArg (fun t => vFlow F G α β x t θ) (by ring))
  rw [hLHS, hhat]
  have htri : ‖b • (∫ s in (0 : ℝ)..1, s • vtFlow F G α β x (b * (j : ℝ) + b * s) θ) +
        b • (∫ s in (0 : ℝ)..1, (1 - s) • vtFlow F G α β x (b * (j : ℝ) + b + b * s) θ)‖ ≤
      b * (∫ s in (0 : ℝ)..1, s * ‖vtFlow F G α β x (b * ((j : ℝ) + s)) θ‖) +
      b * (∫ s in (0 : ℝ)..1, (1 - s) * ‖vtFlow F G α β x (b * (((j + 1 : ℕ) : ℝ) + s)) θ‖) := by
    have h1 := norm_add_le
      (b • ∫ s in (0 : ℝ)..1, s • vtFlow F G α β x (b * (j : ℝ) + b * s) θ)
      (b • ∫ s in (0 : ℝ)..1, (1 - s) • vtFlow F G α β x (b * (j : ℝ) + b + b * s) θ)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hb.le] at h1
    have hA : ‖∫ s in (0 : ℝ)..1, s • vtFlow F G α β x (b * (j : ℝ) + b * s) θ‖ ≤
        ∫ s in (0 : ℝ)..1, s * ‖vtFlow F G α β x (b * ((j : ℝ) + s)) θ‖ := by
      calc _ ≤ ∫ s in (0 : ℝ)..1, ‖s • vtFlow F G α β x (b * (j : ℝ) + b * s) θ‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ = ∫ s in (0 : ℝ)..1, s * ‖vtFlow F G α β x (b * ((j : ℝ) + s)) θ‖ := by
            refine intervalIntegral.integral_congr fun s hs => ?_
            rw [uIcc_of_le zero_le_one] at hs
            rw [norm_smul, Real.norm_of_nonneg hs.1]
            exact congrArg (s * ·) (congrArg (fun t => ‖vtFlow F G α β x t θ‖) (by ring))
    have hB : ‖∫ s in (0 : ℝ)..1, (1 - s) • vtFlow F G α β x (b * (j : ℝ) + b + b * s) θ‖ ≤
        ∫ s in (0 : ℝ)..1, (1 - s) * ‖vtFlow F G α β x (b * (((j + 1 : ℕ) : ℝ) + s)) θ‖ := by
      calc _ ≤ ∫ s in (0 : ℝ)..1, ‖(1 - s) • vtFlow F G α β x (b * (j : ℝ) + b + b * s) θ‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ = ∫ s in (0 : ℝ)..1, (1 - s) * ‖vtFlow F G α β x (b * (((j + 1 : ℕ) : ℝ) + s)) θ‖ := by
            refine intervalIntegral.integral_congr fun s hs => ?_
            rw [uIcc_of_le zero_le_one] at hs
            rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
            exact congrArg ((1 - s) * ·) (congrArg (fun t => ‖vtFlow F G α β x t θ‖) (by push_cast; ring))
    nlinarith
  have hvt_cell1 : Continuous (fun s => ‖vtFlow F G α β x (b * ((j : ℝ) + s)) θ‖) :=
    (Continuous.comp (g := fun t => vtFlow F G α β x t θ) (f := fun s => b * ((j : ℝ) + s))
      hvt_c (continuous_const.mul (continuous_const.add continuous_id))).norm
  have hvt_cell2 : Continuous (fun s => ‖vtFlow F G α β x (b * (((j + 1 : ℕ) : ℝ) + s)) θ‖) :=
    (Continuous.comp (g := fun t => vtFlow F G α β x t θ) (f := fun s => b * (((j + 1 : ℕ) : ℝ) + s))
      hvt_c (continuous_const.mul (continuous_const.add continuous_id))).norm
  have hCS1 : (∫ s in (0 : ℝ)..1, s * ‖vtFlow F G α β x (b * ((j : ℝ) + s)) θ‖) ^ 2 ≤
      (1 / 2) * ∫ s in (0 : ℝ)..1, s * ‖vtFlow F G α β x (b * ((j : ℝ) + s)) θ‖ ^ 2 := by
    have hc := sq_integral_mul_le zero_le_one
      (show ContinuousOn (fun s : ℝ => s) (Icc 0 1) from continuous_id.continuousOn)
      hvt_cell1.continuousOn (fun s hs => hs.1)
    have hint_s : ∫ s in (0 : ℝ)..1, s = 1 / 2 := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => u ^ 2 / 2) s s := fun s _ => by
        simpa using (hasDerivAt_pow 2 s).div_const 2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 1)]
      norm_num
    rw [hint_s] at hc; exact hc
  have hCS2 : (∫ s in (0 : ℝ)..1, (1 - s) * ‖vtFlow F G α β x (b * (((j + 1 : ℕ) : ℝ) + s)) θ‖) ^ 2 ≤
      (1 / 2) * ∫ s in (0 : ℝ)..1, (1 - s) * ‖vtFlow F G α β x (b * (((j + 1 : ℕ) : ℝ) + s)) θ‖ ^ 2 := by
    have hc := sq_integral_mul_le zero_le_one
      (show ContinuousOn (fun s : ℝ => 1 - s) (Icc 0 1) from (continuous_const.sub continuous_id).continuousOn)
      hvt_cell2.continuousOn (fun s hs => sub_nonneg.mpr hs.2)
    have hint_1s : ∫ s in (0 : ℝ)..1, (1 - s) = 1 / 2 := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => u - u ^ 2 / 2) (1 - s) s := fun s _ => by
        have h := (hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)
        refine h.congr_fn_deriv (fun _ => rfl) ?_; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
      norm_num
    rw [hint_1s] at hc; exact hc
  have hI1_nn : 0 ≤ ∫ s in (0 : ℝ)..1, s * ‖vtFlow F G α β x (b * ((j : ℝ) + s)) θ‖ :=
    intervalIntegral.integral_nonneg zero_le_one fun s hs => mul_nonneg hs.1 (norm_nonneg _)
  have hI2_nn : 0 ≤ ∫ s in (0 : ℝ)..1, (1 - s) * ‖vtFlow F G α β x (b * (((j + 1 : ℕ) : ℝ) + s)) θ‖ :=
    intervalIntegral.integral_nonneg zero_le_one fun s hs => mul_nonneg (sub_nonneg.mpr hs.2) (norm_nonneg _)
  set X := ∫ s in (0 : ℝ)..1, s * ‖vtFlow F G α β x (b * ((j : ℝ) + s)) θ‖
  set Y := ∫ s in (0 : ℝ)..1, (1 - s) * ‖vtFlow F G α β x (b * (((j + 1 : ℕ) : ℝ) + s)) θ‖
  set Z := b • (∫ s in (0 : ℝ)..1, s • vtFlow F G α β x (b * (j : ℝ) + b * s) θ) +
    b • (∫ s in (0 : ℝ)..1, (1 - s) • vtFlow F G α β x (b * (j : ℝ) + b + b * s) θ)
  have hsq_le : ‖Z‖ ^ 2 ≤ (b * X + b * Y) ^ 2 :=
    sq_le_sq' (by nlinarith [norm_nonneg Z]) htri
  have h2xy : (b * X + b * Y) ^ 2 ≤ 2 * b ^ 2 * (X ^ 2 + Y ^ 2) := by
    have : 2 * b ^ 2 * (X ^ 2 + Y ^ 2) - (b * X + b * Y) ^ 2 = b ^ 2 * (X - Y) ^ 2 := by ring
    nlinarith [sq_nonneg (b * (X - Y))]
  nlinarith [hsq_le, h2xy, hCS1, hCS2]

/-- Convexity of reciprocal against `(i + s)²`:
    `∫_0^1 (i + s)² / ((1 - s) ℓ + s r) ds ≤ (6i² + 4i + 1)/(12 ℓ) + (6i² + 8i + 3)/(12 r)`. -/
private lemma integral_inv_qCell_le {N : ℕ} (hN : 2 ≤ N) {q : Fin (N - 1) → ℝ}
    (hq : ∀ j, 0 < q j) (i : Fin N) :
    ∫ s in (0 : ℝ)..1, ((i.1 : ℝ) + s) ^ 2 / qCell hN q i s ≤ (angularDiag hN q i)⁻¹ := by
  have hℓ : 0 < qEll hN q i := qEll_pos hN hq i
  have hr : 0 < qArr hN q i := qArr_pos hN hq i
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
      ((i.1 : ℝ) + s) ^ 2 / qCell hN q i s ≤
      ((i.1 : ℝ) + s) ^ 2 * ((1 - s) / qEll hN q i + s / qArr hN q i) := by
    intro s hs
    have hqc : 0 < qCell hN q i s := qCell_pos hN hq i hs
    have hinv : 1 / qCell hN q i s ≤ (1 - s) / qEll hN q i + s / qArr hN q i := by
      rw [div_le_iff₀ hqc]
      have hdiff : ((1 - s) / qEll hN q i + s / qArr hN q i) * qCell hN q i s - 1 =
          s * (1 - s) * (qEll hN q i - qArr hN q i) ^ 2 / (qEll hN q i * qArr hN q i) := by
        unfold qCell; field_simp [hℓ.ne', hr.ne']; ring
      have hnn : 0 ≤ s * (1 - s) * (qEll hN q i - qArr hN q i) ^ 2 / (qEll hN q i * qArr hN q i) :=
        div_nonneg (mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) (sq_nonneg _))
          (mul_pos hℓ hr).le
      linarith
    have := mul_le_mul_of_nonneg_left hinv (sq_nonneg ((i.1 : ℝ) + s))
    simpa [div_eq_mul_inv] using this
  have hcontL : ContinuousOn (fun s => ((i.1 : ℝ) + s) ^ 2 / qCell hN q i s) (Icc 0 1) :=
    (((continuous_const.add continuous_id).pow 2).continuousOn).div
      ((((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).continuousOn)
      (fun s hs => (qCell_pos hN hq i hs).ne')
  have hcontR : Continuous (fun s => ((i.1 : ℝ) + s) ^ 2 * ((1 - s) / qEll hN q i + s / qArr hN q i)) :=
    ((continuous_const.add continuous_id).pow 2).mul
      (((continuous_const.sub continuous_id).div_const _).add (continuous_id.div_const _))
  have hle := intervalIntegral.integral_mono_on zero_le_one
    ((hcontL.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable (μ := volume))
    (hcontR.intervalIntegrable 0 1) hpt
  have hval : ∫ s in (0 : ℝ)..1,
      ((i.1 : ℝ) + s) ^ 2 * ((1 - s) / qEll hN q i + s / qArr hN q i) = (angularDiag hN q i)⁻¹ := by
    let F : ℝ → ℝ := fun s =>
      ((i.1 : ℝ) ^ 2 * (s - s ^ 2 / 2) + 2 * (i.1 : ℝ) * (s ^ 2 / 2 - s ^ 3 / 3) +
        (s ^ 3 / 3 - s ^ 4 / 4)) / qEll hN q i +
      ((i.1 : ℝ) ^ 2 * (s ^ 2 / 2) + 2 * (i.1 : ℝ) * (s ^ 3 / 3) + (s ^ 4 / 4)) / qArr hN q i
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt F (((i.1 : ℝ) + s) ^ 2 * ((1 - s) / qEll hN q i + s / qArr hN q i)) s := by
      intro s _
      have h1 := (((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)).const_mul ((i.1 : ℝ) ^ 2)).add
        ((((hasDerivAt_pow 2 s).div_const 2).sub ((hasDerivAt_pow 3 s).div_const 3)).const_mul (2 * (i.1 : ℝ)))
      have h1' := (h1.add (((hasDerivAt_pow 3 s).div_const 3).sub ((hasDerivAt_pow 4 s).div_const 4))).div_const
        (qEll hN q i)
      have h2 := ((((hasDerivAt_pow 2 s).div_const 2).const_mul ((i.1 : ℝ) ^ 2)).add
        (((hasDerivAt_pow 3 s).div_const 3).const_mul (2 * (i.1 : ℝ)))).add
        ((hasDerivAt_pow 4 s).div_const 4)
      have htot := h1'.add (h2.div_const (qArr hN q i))
      refine htot.congr_fn_deriv (fun y => by simp [F]) ?_
      field_simp [hℓ.ne', hr.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcontR.intervalIntegrable 0 1)]
    unfold angularDiag; rw [inv_inv]
    simp only [F]
    field_simp [hℓ.ne', hr.ne']; ring
  linarith

/-- Single-cell angular energy bound via `[δ, 1]` truncation + limit `δ → 0+`. -/
private lemma angular_cell_energy_le {n N : ℕ} (hN : 2 ≤ N)
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (D b : ℝ) (hD : 0 ≤ D) (hb : 0 < b)
    (hx : ‖x‖ = 1)
    (hJ : ∀ w : EuclideanSpace ℂ (Fin n),
      let E := F.1 * Matrix.diagonal α * F.1ᴴ - G.1 * Matrix.diagonal β * G.1ᴴ
      ‖toEuclideanLin E w‖ ^ 2 + ‖toEuclideanLin Eᴴ w‖ ^ 2 ≤ 2 * D ^ 2 * ‖w‖ ^ 2)
    {q : Fin (N - 1) → ℝ} (hq : ∀ j, 0 < q j) (i : Fin N) :
    angularDiag hN q i *
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖hCell F G α β x b i θ‖ ^ 2) ≤
      b ^ 2 * ∫ s in (0 : ℝ)..1, qCell hN q i s *
        (D ^ 2 - (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖vtFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ^ 2) := by
  let Evt : ℝ → ℝ := fun s =>
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖vtFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ^ 2
  let Eh : ℝ → ℝ := fun s =>
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ^ 2
  have hEvt_cont : Continuous Evt :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (show Continuous (fun p : ℝ × ℝ => ‖vtFlow F G α β x (b * ((i.1 : ℝ) + p.1)) p.2‖ ^ 2) from
        (continuous_vtFlow_cell_pair F G α β x b i.1).norm.pow 2) 0 (2 * Real.pi))
  have hEh_cont : Continuous Eh :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (show Continuous (fun p : ℝ × ℝ => ‖hFlow F G α β x (b * ((i.1 : ℝ) + p.1)) p.2‖ ^ 2) from
        (continuous_hFlow_cell_pair F G α β x b i.1).norm.pow 2) 0 (2 * Real.pi))
  have hEvt_le : ∀ s : ℝ, Evt s ≤ D ^ 2 := by
    intro s
    have hpt : ∀ θ : ℝ, ‖vtFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ^ 2 ≤ D ^ 2 := fun θ => by
      have h1 := (pointwise_polar_deriv_energy F G α β x D hD hx hJ (b * ((i.1 : ℝ) + s)) θ).1
      nlinarith [norm_nonneg (vtFlow F G α β x (b * ((i.1 : ℝ) + s)) θ)]
    have hc : Continuous (fun θ => ‖vtFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ^ 2) :=
      (continuous_vtFlow_θ F G α β x (b * ((i.1 : ℝ) + s))).norm.pow 2
    have h1 := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (hc.intervalIntegrable 0 (2 * Real.pi)) (intervalIntegrable_const (μ := volume)) (fun θ _ => hpt θ)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)
    have hR : (2 * Real.pi)⁻¹ * (2 * Real.pi * D ^ 2) = D ^ 2 := by field_simp [Real.pi_pos.ne']
    linarith
  have hA_pos : 0 < angularDiag hN q i := angularDiag_pos hN hq i
  let L : ℝ → ℝ := fun δ =>
    angularDiag hN q i * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖∫ s in δ..1, hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ^ 2)
  set RHS : ℝ := b ^ 2 * ∫ s in (0 : ℝ)..1, qCell hN q i s * (D ^ 2 - Evt s)
  have hL_le : ∀ δ ∈ Ioo (0 : ℝ) 1, L δ ≤ RHS := by
    intro δ hδ
    have hδ1 : δ ≤ 1 := hδ.2.le
    have hq_cont : Continuous (qCell hN q i) :=
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    have hpos_is : ∀ s ∈ Icc δ 1, 0 < (i.1 : ℝ) + s := fun s hs => by
      have : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
      linarith [hδ.1, hs.1]
    have hq_pos_δ : ∀ s ∈ Icc δ 1, 0 < qCell hN q i s := fun s hs =>
      qCell_pos hN hq i ⟨le_trans hδ.1.le hs.1, hs.2⟩
    have hw_cont : ContinuousOn (fun s => ((i.1 : ℝ) + s) ^ 2 / qCell hN q i s) (Icc δ 1) :=
      (((continuous_const.add continuous_id).pow 2).continuousOn).div hq_cont.continuousOn
        (fun s hs => (hq_pos_δ s hs).ne')
    have hI_le_Ainv : ∫ s in δ..1, ((i.1 : ℝ) + s) ^ 2 / qCell hN q i s ≤ (angularDiag hN q i)⁻¹ := by
      have h01_c : ContinuousOn (fun s => ((i.1 : ℝ) + s) ^ 2 / qCell hN q i s) (Icc 0 1) :=
        (((continuous_const.add continuous_id).pow 2).continuousOn).div hq_cont.continuousOn
          (fun s hs => (qCell_pos hN hq i hs).ne')
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((h01_c.mono (by rw [uIcc_of_le hδ.1.le]; exact Icc_subset_Icc_right hδ1)).intervalIntegrable (μ := volume))
        ((h01_c.mono (by rw [uIcc_of_le hδ1]; exact Icc_subset_Icc_left hδ.1.le)).intervalIntegrable (μ := volume))
      have h0δ_nn : 0 ≤ ∫ s in (0 : ℝ)..δ, ((i.1 : ℝ) + s) ^ 2 / qCell hN q i s :=
        intervalIntegral.integral_nonneg hδ.1.le fun s hs =>
          div_nonneg (sq_nonneg _) (qCell_pos hN hq i ⟨hs.1, le_trans hs.2 hδ1⟩).le
      linarith [integral_inv_qCell_le hN hq i]
    have hθ_bound : ∀ θ : ℝ,
        ‖∫ s in δ..1, hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ^ 2 ≤
        (angularDiag hN q i)⁻¹ *
          ∫ s in δ..1, (qCell hN q i s / ((i.1 : ℝ) + s) ^ 2) *
            ‖hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ^ 2 := by
      intro θ
      have hh_c := continuous_hFlow_cell_s F G α β x b i.1 θ
      have hnorm : ‖∫ s in δ..1, hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ≤
          ∫ s in δ..1, ‖hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ :=
        intervalIntegral.norm_integral_le_integral_norm hδ1
      have hrewrite : ∫ s in δ..1, ‖hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ =
          ∫ s in δ..1, (((i.1 : ℝ) + s) ^ 2 / qCell hN q i s) *
            ((qCell hN q i s / ((i.1 : ℝ) + s) ^ 2) * ‖hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le hδ1] at hs
        have h1 : (i.1 : ℝ) + s ≠ 0 := (hpos_is s hs).ne'
        have h2 : qCell hN q i s ≠ 0 := (hq_pos_δ s hs).ne'
        field_simp [h1, h2]
      have hf_cont : ContinuousOn (fun s => (qCell hN q i s / ((i.1 : ℝ) + s) ^ 2) *
          ‖hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖) (Icc δ 1) :=
        (hq_cont.continuousOn.div (((continuous_const.add continuous_id).pow 2).continuousOn)
          (fun s hs => pow_ne_zero 2 (hpos_is s hs).ne')).mul hh_c.norm.continuousOn
      have hcs := sq_integral_mul_le hδ1 hw_cont hf_cont
        (fun s hs => div_nonneg (sq_nonneg _) (hq_pos_δ s hs).le)
      rw [← hrewrite] at hcs
      have hsimp_rhs : ∫ s in δ..1, (((i.1 : ℝ) + s) ^ 2 / qCell hN q i s) *
          ((qCell hN q i s / ((i.1 : ℝ) + s) ^ 2) * ‖hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖) ^ 2 =
          ∫ s in δ..1, (qCell hN q i s / ((i.1 : ℝ) + s) ^ 2) *
            ‖hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ^ 2 := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le hδ1] at hs
        have h1 : (i.1 : ℝ) + s ≠ 0 := (hpos_is s hs).ne'
        have h2 : qCell hN q i s ≠ 0 := (hq_pos_δ s hs).ne'
        field_simp [h1, h2]
      rw [hsimp_rhs] at hcs
      have hsq_nn : 0 ≤ ∫ s in δ..1, (qCell hN q i s / ((i.1 : ℝ) + s) ^ 2) *
          ‖hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ^ 2 :=
        intervalIntegral.integral_nonneg hδ1 fun s hs =>
          mul_nonneg (div_nonneg (hq_pos_δ s hs).le (sq_nonneg _)) (sq_nonneg _)
      have hnn_int : 0 ≤ ∫ s in δ..1, ‖hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ :=
        intervalIntegral.integral_nonneg hδ1 fun s _ => norm_nonneg _
      have hnorm_sq : ‖∫ s in δ..1, hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ^ 2 ≤
          (∫ s in δ..1, ‖hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (∫ s in δ..1, hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ)]) hnorm
      have hmul_le := mul_le_mul_of_nonneg_right hI_le_Ainv hsq_nn
      linarith
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hh_swap_c : Continuous (fun p : ℝ × ℝ => hFlow F G α β x (b * ((i.1 : ℝ) + p.2)) p.1) :=
      Continuous.comp (g := fun q : ℝ × ℝ => hFlow F G α β x (b * ((i.1 : ℝ) + q.1)) q.2)
        (f := fun p : ℝ × ℝ => (p.2, p.1))
        (continuous_hFlow_cell_pair F G α β x b i.1) (continuous_snd.prodMk continuous_fst)
    have hLHS_cont : Continuous (fun θ => ‖∫ s in δ..1, hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ^ 2) :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hh_swap_c δ 1).norm.pow 2
    let ker : ℝ → ℝ → ℝ := fun s θ =>
      (qCell hN q i (max δ s) / ((i.1 : ℝ) + max δ s) ^ 2) *
        ‖hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ^ 2
    have hker_cont : Continuous (Function.uncurry ker) := by
      refine Continuous.mul ?_ ((continuous_hFlow_cell_pair F G α β x b i.1).norm.pow 2)
      exact (hq_cont.comp (continuous_const.max continuous_fst)).div
        ((continuous_const.add (continuous_const.max continuous_fst)).pow 2)
        (fun p => pow_ne_zero 2 (by
          have h0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
          have hpos : (0 : ℝ) < (i.1 : ℝ) + max δ p.1 := by linarith [le_max_left δ p.1, hδ.1]
          exact hpos.ne'))
    have hker_eq : ∀ θ : ℝ,
        ∫ s in δ..1, (qCell hN q i s / ((i.1 : ℝ) + s) ^ 2) *
          ‖hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ^ 2 =
        ∫ s in δ..1, ker s θ := fun θ => by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hδ1] at hs
      simp [ker, max_eq_right hs.1]
    have hker_swap_cont : Continuous (Function.uncurry fun θ s => ker s θ) :=
      Continuous.comp (g := Function.uncurry ker) (f := fun p : ℝ × ℝ => (p.2, p.1))
        hker_cont (continuous_snd.prodMk continuous_fst)
    have hker_int_cont : Continuous (fun θ => ∫ s in δ..1, ker s θ) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hker_swap_cont δ 1
    have havg : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖∫ s in δ..1, hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ^ 2 ≤
        (angularDiag hN q i)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in δ..1, ker s θ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on h2pi_pos.le
        (hLHS_cont.intervalIntegrable 0 (2 * Real.pi))
        ((continuous_const.mul hker_int_cont).intervalIntegrable 0 (2 * Real.pi))
        (fun θ _ => by rw [← hker_eq θ]; exact hθ_bound θ)
    have hswap : ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in δ..1, ker s θ =
        ∫ s in δ..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), ker s θ :=
      (intervalIntegral_swap_continuous hker_cont δ 1 0 (2 * Real.pi)).symm
    rw [hswap] at havg
    have hL_step : L δ ≤ ∫ s in δ..1, (qCell hN q i s / ((i.1 : ℝ) + s) ^ 2) * Eh s := by
      have hmul := mul_le_mul_of_nonneg_left havg (mul_nonneg hA_pos.le (inv_nonneg.mpr h2pi_pos.le))
      have hR : angularDiag hN q i * (2 * Real.pi)⁻¹ *
          ((angularDiag hN q i)⁻¹ * ∫ s in δ..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), ker s θ) =
          ∫ s in δ..1, (qCell hN q i s / ((i.1 : ℝ) + s) ^ 2) * Eh s := by
        have hcancel : angularDiag hN q i * (2 * Real.pi)⁻¹ * (angularDiag hN q i)⁻¹ =
            (2 * Real.pi)⁻¹ := by field_simp [hA_pos.ne']
        rw [← mul_assoc, hcancel, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le hδ1] at hs
        simp only [ker, max_eq_right hs.1, Eh]
        rw [intervalIntegral.integral_const_mul]
        ring
      have hL_eq : L δ = angularDiag hN q i * (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖∫ s in δ..1, hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ^ 2 := by
        dsimp only [L]; ring
      linarith
    have hpolar_s : ∀ s ∈ Icc δ 1,
        (qCell hN q i s / ((i.1 : ℝ) + s) ^ 2) * Eh s ≤
        b ^ 2 * (qCell hN q i s * (D ^ 2 - Evt s)) := by
      intro s hs
      have ht_pos : 0 < b * ((i.1 : ℝ) + s) := mul_pos hb (hpos_is s hs)
      have hp := polar_energy_unitaryFlow F G α β x D hD hx hJ ht_pos
      change Evt s + (b * ((i.1 : ℝ) + s))⁻¹ ^ 2 * Eh s ≤ D ^ 2 at hp
      have hEh_le : Eh s ≤ b ^ 2 * ((i.1 : ℝ) + s) ^ 2 * (D ^ 2 - Evt s) := by
        have h1 : (b * ((i.1 : ℝ) + s))⁻¹ ^ 2 * Eh s ≤ D ^ 2 - Evt s := by linarith
        have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg (b * ((i.1 : ℝ) + s)))
        have hL' : (b * ((i.1 : ℝ) + s)) ^ 2 * ((b * ((i.1 : ℝ) + s))⁻¹ ^ 2 * Eh s) = Eh s := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht_pos.ne', one_pow, one_mul]
        have hR' : (b * ((i.1 : ℝ) + s)) ^ 2 * (D ^ 2 - Evt s) =
            b ^ 2 * ((i.1 : ℝ) + s) ^ 2 * (D ^ 2 - Evt s) := by ring
        linarith
      have hcoeff_nn : 0 ≤ qCell hN q i s / ((i.1 : ℝ) + s) ^ 2 :=
        div_nonneg (hq_pos_δ s hs).le (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left hEh_le hcoeff_nn
      have hR' : (qCell hN q i s / ((i.1 : ℝ) + s) ^ 2) *
          (b ^ 2 * ((i.1 : ℝ) + s) ^ 2 * (D ^ 2 - Evt s)) =
          b ^ 2 * (qCell hN q i s * (D ^ 2 - Evt s)) := by
        field_simp [(hpos_is s hs).ne']
      linarith
    have hint_δ : ∫ s in δ..1, (qCell hN q i s / ((i.1 : ℝ) + s) ^ 2) * Eh s ≤
        b ^ 2 * ∫ s in δ..1, qCell hN q i s * (D ^ 2 - Evt s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hδ1 ?_ ?_ hpolar_s
      · exact (((hq_cont.continuousOn.div (((continuous_const.add continuous_id).pow 2).continuousOn)
          (fun s hs => pow_ne_zero 2 (hpos_is s hs).ne')).mul hEh_cont.continuousOn).mono
          (by rw [uIcc_of_le hδ1])).intervalIntegrable (μ := volume)
      · exact (show Continuous (fun s => b ^ 2 * (qCell hN q i s * (D ^ 2 - Evt s))) from
          continuous_const.mul (hq_cont.mul (continuous_const.sub hEvt_cont))).intervalIntegrable δ 1
    have hδ_to_0 : ∫ s in δ..1, qCell hN q i s * (D ^ 2 - Evt s) ≤
        ∫ s in (0 : ℝ)..1, qCell hN q i s * (D ^ 2 - Evt s) := by
      have hc : Continuous (fun s => qCell hN q i s * (D ^ 2 - Evt s)) :=
        hq_cont.mul (continuous_const.sub hEvt_cont)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (μ := volume) 0 δ) (hc.intervalIntegrable (μ := volume) δ 1)
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..δ, qCell hN q i s * (D ^ 2 - Evt s) :=
        intervalIntegral.integral_nonneg hδ.1.le fun s hs =>
          mul_nonneg (qCell_pos hN hq i ⟨hs.1, le_trans hs.2 hδ1⟩).le (sub_nonneg.mpr (hEvt_le s))
      linarith
    have hmul_b := mul_le_mul_of_nonneg_left hδ_to_0 (sq_nonneg b)
    linarith
  -- Uniform δ → 0+ comparison: ‖∫_0^δ h‖ ≤ 2δ implies ‖∫_0^1 h‖² - 8δ ≤ ‖∫_δ^1 h‖² for all θ!
  have hh_norm_le2 : ∀ s θ : ℝ, ‖hFlow F G α β x s θ‖ ≤ 2 := fun s θ => by
    unfold hFlow
    calc ‖vFlow F G α β x s θ - mFlow F G α β x s‖
        ≤ ‖vFlow F G α β x s θ‖ + ‖mFlow F G α β x s‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
          have h1 : ‖vFlow F G α β x s θ‖ = 1 := by rw [norm_vFlow, hx]
          have h2 : ‖mFlow F G α β x s‖ ≤ 1 := by rw [← hx]; exact norm_mFlow_le F G α β x s
          linarith
      _ = 2 := by norm_num
  have hL0_sub_Lδ : ∀ δ ∈ Ioo (0 : ℝ) 1, L 0 - angularDiag hN q i * (8 * δ) ≤ L δ := by
    intro δ hδ
    have hpt_θ : ∀ θ : ℝ,
        ‖∫ s in (0 : ℝ)..1, hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ^ 2 - 8 * δ ≤
        ‖∫ s in δ..1, hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ^ 2 := by
      intro θ
      have hhc := continuous_hFlow_cell_s F G α β x b i.1 θ
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hhc.intervalIntegrable (μ := volume) 0 δ) (hhc.intervalIntegrable (μ := volume) δ 1)
      have h0δ : ‖∫ s in (0 : ℝ)..δ, hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ≤ 2 * δ := by
        calc _ ≤ ∫ s in (0 : ℝ)..δ, ‖hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ :=
              intervalIntegral.norm_integral_le_integral_norm hδ.1.le
          _ ≤ ∫ _ in (0 : ℝ)..δ, (2 : ℝ) :=
              intervalIntegral.integral_mono_on hδ.1.le
                (hhc.norm.intervalIntegrable 0 δ) intervalIntegrable_const
                (fun s _ => hh_norm_le2 _ θ)
          _ = 2 * δ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
      have h01 : ‖∫ s in (0 : ℝ)..1, hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ≤ 2 := by
        calc _ ≤ ∫ s in (0 : ℝ)..1, ‖hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ :=
              intervalIntegral.norm_integral_le_integral_norm zero_le_one
          _ ≤ ∫ _ in (0 : ℝ)..1, (2 : ℝ) :=
              intervalIntegral.integral_mono_on zero_le_one
                (hhc.norm.intervalIntegrable 0 1) intervalIntegrable_const
                (fun s _ => hh_norm_le2 _ θ)
          _ = 2 := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
      have htri : ‖∫ s in (0 : ℝ)..1, hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ≤
          ‖∫ s in (0 : ℝ)..δ, hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ +
          ‖∫ s in δ..1, hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ := by
        rw [← hsplit]; exact norm_add_le _ _
      set A := ‖∫ s in (0 : ℝ)..1, hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖
      set B := ‖∫ s in δ..1, hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖
      have hA_nn : 0 ≤ A := norm_nonneg _
      have hB_nn : 0 ≤ B := norm_nonneg _
      have hAB : A - 2 * δ ≤ B := by linarith
      by_cases hcase : A ≤ 2 * δ
      · nlinarith [sq_nonneg B, hA_nn, h01, hδ.1]
      · have hsq : (A - 2 * δ) ^ 2 ≤ B ^ 2 := by nlinarith
        nlinarith [sq_nonneg δ, h01, hδ.1]
    have hh_swap_c : Continuous (Function.uncurry fun θ s => hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ) :=
      Continuous.comp (g := fun q : ℝ × ℝ => hFlow F G α β x (b * ((i.1 : ℝ) + q.1)) q.2)
        (f := fun p : ℝ × ℝ => (p.2, p.1))
        (continuous_hFlow_cell_pair F G α β x b i.1) (continuous_snd.prodMk continuous_fst)
    have hc0 : Continuous (fun θ => ‖∫ s in (0 : ℝ)..1, hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ^ 2) :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hh_swap_c 0 1).norm.pow 2
    have hcδ : Continuous (fun θ => ‖∫ s in δ..1, hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ^ 2) :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hh_swap_c δ 1).norm.pow 2
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hint := intervalIntegral.integral_mono_on (μ := volume) h2pi_pos.le
      ((hc0.sub continuous_const).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      (hcδ.intervalIntegrable (μ := volume) 0 (2 * Real.pi)) (fun θ _ => hpt_θ θ)
    dsimp only [Pi.sub_apply] at hint
    rw [intervalIntegral.integral_sub (hc0.intervalIntegrable (μ := volume) 0 (2 * Real.pi)) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    have hmul := mul_le_mul_of_nonneg_left hint (mul_nonneg hA_pos.le (inv_nonneg.mpr h2pi_pos.le))
    have hcalc : angularDiag hN q i * (2 * Real.pi)⁻¹ *
        ((∫ θ in (0 : ℝ)..(2 * Real.pi), ‖∫ s in (0 : ℝ)..1, hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ^ 2) -
          2 * Real.pi * (8 * δ)) =
        L 0 - angularDiag hN q i * (8 * δ) := by
      dsimp only [L]; field_simp [Real.pi_pos.ne']
    have hR_eq : angularDiag hN q i * (2 * Real.pi)⁻¹ *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖∫ s in δ..1, hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ^ 2) = L δ := by
      dsimp only [L]; ring
    linarith
  have hL0_le : L 0 ≤ RHS := by
    by_contra hgt
    push Not at hgt
    set δ := min (1 / 2 : ℝ) ((L 0 - RHS) / (16 * angularDiag hN q i))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have h1 := hL0_sub_Lδ δ ⟨hδ_pos, hδ_lt1⟩
    have h2 := hL_le δ ⟨hδ_pos, hδ_lt1⟩
    have hδ_le : δ ≤ (L 0 - RHS) / (16 * angularDiag hN q i) := min_le_right _ _
    have h3 : angularDiag hN q i * (8 * δ) ≤ (L 0 - RHS) / 2 := by
      have hm := mul_le_mul_of_nonneg_left hδ_le (by positivity : (0 : ℝ) ≤ 8 * angularDiag hN q i)
      have hR : 8 * angularDiag hN q i * ((L 0 - RHS) / (16 * angularDiag hN q i)) = (L 0 - RHS) / 2 := by
        field_simp [hA_pos.ne']; ring
      linarith
    linarith
  have hL0_eq : L 0 = angularDiag hN q i *
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖hCell F G α β x b i θ‖ ^ 2) := by
    dsimp only [L]
    have hi_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖∫ s in (0 : ℝ)..1, hFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ^ 2) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖hCell F G α β x b i θ‖ ^ 2 :=
      intervalIntegral.integral_congr fun θ _ => by rw [← hCell_eq_integral]
    rw [hi_eq]
  rw [← hL0_eq]
  exact hL0_le

/-- Inequality (4): full discrete energy inequality on circles:
    `∑_{j=0}^{N-2} q_j E(v_{j+1} - v_j) + ∑_{i=0}^{N-1} A_i E(h_i) ≤ D² b² L_q`. -/
theorem discrete_energy_ineq {n N : ℕ} (hN : 2 ≤ N)
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (D b : ℝ) (hD : 0 ≤ D) (hb : 0 < b)
    (hx : ‖x‖ = 1)
    (hJ : ∀ w : EuclideanSpace ℂ (Fin n),
      let E := F.1 * Matrix.diagonal α * F.1ᴴ - G.1 * Matrix.diagonal β * G.1ᴴ
      ‖toEuclideanLin E w‖ ^ 2 + ‖toEuclideanLin Eᴴ w‖ ^ 2 ≤ 2 * D ^ 2 * ‖w‖ ^ 2)
    {q : Fin (N - 1) → ℝ} (hq : ∀ j, 0 < q j) :
    (∑ j : Fin (N - 1), q j *
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖vCell F G α β x b (j.1 + 1) θ - vCell F G α β x b j.1 θ‖ ^ 2)) +
    (∑ i : Fin N, angularDiag hN q i *
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖hCell F G α β x b i.1 θ‖ ^ 2)) ≤
    D ^ 2 * b ^ 2 * totalWeightL hN q := by
  let Evt : Fin N → ℝ → ℝ := fun i s =>
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖vtFlow F G α β x (b * ((i.1 : ℝ) + s)) θ‖ ^ 2
  have hEvt_cont : ∀ i : Fin N, Continuous (Evt i) := fun i =>
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (show Continuous (fun p : ℝ × ℝ => ‖vtFlow F G α β x (b * ((i.1 : ℝ) + p.1)) p.2‖ ^ 2) from
        (continuous_vtFlow_cell_pair F G α β x b i.1).norm.pow 2) 0 (2 * Real.pi))
  have hEvt_nn : ∀ (i : Fin N) (s : ℝ), 0 ≤ Evt i s := fun i s =>
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun θ _ => sq_nonneg _)
  have hdiff_j : ∀ j : Fin (N - 1),
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖vCell F G α β x b (j.1 + 1) θ - vCell F G α β x b j.1 θ‖ ^ 2 ≤
      b ^ 2 * ((∫ s in (0 : ℝ)..1, s * Evt ⟨j.1, by omega⟩ s) +
               (∫ s in (0 : ℝ)..1, (1 - s) * Evt ⟨j.1 + 1, by omega⟩ s)) := by
    intro j
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hL_c : Continuous (fun θ => ‖vCell F G α β x b (j.1 + 1) θ - vCell F G α β x b j.1 θ‖ ^ 2) :=
      ((continuous_vCell F G α β x b (j.1 + 1)).sub (continuous_vCell F G α β x b j.1)).norm.pow 2
    let f1 : ℝ → ℝ → ℝ := fun s θ => s * ‖vtFlow F G α β x (b * ((j.1 : ℝ) + s)) θ‖ ^ 2
    let f2 : ℝ → ℝ → ℝ := fun s θ => (1 - s) * ‖vtFlow F G α β x (b * (((j.1 + 1 : ℕ) : ℝ) + s)) θ‖ ^ 2
    have hf1_c : Continuous (Function.uncurry f1) :=
      continuous_fst.mul ((continuous_vtFlow_cell_pair F G α β x b j.1).norm.pow 2)
    have hf2_c : Continuous (Function.uncurry f2) :=
      (continuous_const.sub continuous_fst).mul ((continuous_vtFlow_cell_pair F G α β x b (j.1 + 1)).norm.pow 2)
    have hf1_swap : Continuous (Function.uncurry fun θ s => f1 s θ) :=
      Continuous.comp (g := Function.uncurry f1) (f := fun p : ℝ × ℝ => (p.2, p.1))
        hf1_c (continuous_snd.prodMk continuous_fst)
    have hf2_swap : Continuous (Function.uncurry fun θ s => f2 s θ) :=
      Continuous.comp (g := Function.uncurry f2) (f := fun p : ℝ × ℝ => (p.2, p.1))
        hf2_c (continuous_snd.prodMk continuous_fst)
    have hR1_c : Continuous (fun θ => ∫ s in (0 : ℝ)..1, f1 s θ) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf1_swap 0 1
    have hR2_c : Continuous (fun θ => ∫ s in (0 : ℝ)..1, f2 s θ) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf2_swap 0 1
    have hint := intervalIntegral.integral_mono_on h2pi_pos.le
      (hL_c.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      ((show Continuous (fun θ => b ^ 2 * ((∫ s in (0 : ℝ)..1, f1 s θ) + (∫ s in (0 : ℝ)..1, f2 s θ))) from
        continuous_const.mul (hR1_c.add hR2_c)).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      (fun θ _ => norm_sq_vCell_diff_le F G α β x hb j.1 θ)
    rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hR1_c.intervalIntegrable 0 (2 * Real.pi))
          (hR2_c.intervalIntegrable 0 (2 * Real.pi)),
        ← intervalIntegral_swap_continuous hf1_c 0 1 0 (2 * Real.pi),
        ← intervalIntegral_swap_continuous hf2_c 0 1 0 (2 * Real.pi)] at hint
    have hmul := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr h2pi_pos.le)
    have hI1 : (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), f1 s θ =
        ∫ s in (0 : ℝ)..1, s * Evt ⟨j.1, by omega⟩ s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [f1, Evt, intervalIntegral.integral_const_mul]; ring
    have hI2 : (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), f2 s θ =
        ∫ s in (0 : ℝ)..1, (1 - s) * Evt ⟨j.1 + 1, by omega⟩ s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [f2, Evt, intervalIntegral.integral_const_mul]; ring
    have hRHS_eq : (2 * Real.pi)⁻¹ * (b ^ 2 *
        ((∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), f1 s θ) +
         (∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), f2 s θ))) =
        b ^ 2 * ((∫ s in (0 : ℝ)..1, s * Evt ⟨j.1, by omega⟩ s) +
                 (∫ s in (0 : ℝ)..1, (1 - s) * Evt ⟨j.1 + 1, by omega⟩ s)) := by
      rw [← hI1, ← hI2]; ring
    linarith
  have hrad_sum : (∑ j : Fin (N - 1), q j *
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖vCell F G α β x b (j.1 + 1) θ - vCell F G α β x b j.1 θ‖ ^ 2)) ≤
      b ^ 2 * ∑ i : Fin N, ∫ s in (0 : ℝ)..1, qCell hN q i s * Evt i s := by
    calc _ ≤ ∑ j : Fin (N - 1), q j * (b ^ 2 *
            ((∫ s in (0 : ℝ)..1, s * Evt ⟨j.1, by omega⟩ s) +
             (∫ s in (0 : ℝ)..1, (1 - s) * Evt ⟨j.1 + 1, by omega⟩ s))) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hdiff_j j) (hq j).le
      _ = b ^ 2 * ((∑ j : Fin (N - 1), q j * ∫ s in (0 : ℝ)..1, s * Evt ⟨j.1, by omega⟩ s) +
                   (∑ j : Fin (N - 1), q j * ∫ s in (0 : ℝ)..1, (1 - s) * Evt ⟨j.1 + 1, by omega⟩ s)) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ b ^ 2 * ∑ i : Fin N, ∫ s in (0 : ℝ)..1, qCell hN q i s * Evt i s := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg b)
          have hS1 : ∑ j : Fin (N - 1), q j * ∫ s in (0 : ℝ)..1, s * Evt ⟨j.1, by omega⟩ s =
              ∑ i : Fin N, if h : i.1 + 1 < N then
                q ⟨i.1, by omega⟩ * ∫ s in (0 : ℝ)..1, s * Evt i s else 0 := by
            cases N with
            | zero => omega
            | succ M =>
              rw [Fin.sum_univ_castSucc]
              simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hj : j.1 + 1 < M + 1 := Nat.succ_lt_succ j.2
              simp [hj]; left; rfl
          have hS2 : ∑ j : Fin (N - 1), q j * ∫ s in (0 : ℝ)..1, (1 - s) * Evt ⟨j.1 + 1, by omega⟩ s =
              ∑ i : Fin N, if h : 0 < i.1 then
                q ⟨i.1 - 1, by omega⟩ * ∫ s in (0 : ℝ)..1, (1 - s) * Evt i s else 0 := by
            cases N with
            | zero => omega
            | succ M =>
              rw [Fin.sum_univ_succ]
              simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp; left; rfl
          rw [hS1, hS2, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : (if h : i.1 + 1 < N then q ⟨i.1, by omega⟩ * ∫ s in (0 : ℝ)..1, s * Evt i s else 0) ≤
              qArr hN q i * ∫ s in (0 : ℝ)..1, s * Evt i s := by
            unfold qArr; split_ifs with h
            · exact le_rfl
            · exact mul_nonneg (hq _).le (intervalIntegral.integral_nonneg zero_le_one fun s hs =>
                mul_nonneg hs.1 (hEvt_nn i s))
          have h2 : (if h : 0 < i.1 then q ⟨i.1 - 1, by omega⟩ * ∫ s in (0 : ℝ)..1, (1 - s) * Evt i s else 0) ≤
              qEll hN q i * ∫ s in (0 : ℝ)..1, (1 - s) * Evt i s := by
            unfold qEll; split_ifs with h
            · exact le_rfl
            · exact mul_nonneg (hq _).le (intervalIntegral.integral_nonneg zero_le_one fun s hs =>
                mul_nonneg (sub_nonneg.mpr hs.2) (hEvt_nn i s))
          have hcomb : qArr hN q i * (∫ s in (0 : ℝ)..1, s * Evt i s) +
              qEll hN q i * (∫ s in (0 : ℝ)..1, (1 - s) * Evt i s) =
              ∫ s in (0 : ℝ)..1, qCell hN q i s * Evt i s := by
            rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
                ← intervalIntegral.integral_add
                  ((show Continuous (fun s => qArr hN q i * (s * Evt i s)) from
                    continuous_const.mul (continuous_id.mul (hEvt_cont i))).intervalIntegrable 0 1)
                  ((show Continuous (fun s => qEll hN q i * ((1 - s) * Evt i s)) from
                    continuous_const.mul ((continuous_const.sub continuous_id).mul (hEvt_cont i))).intervalIntegrable 0 1)]
            refine intervalIntegral.integral_congr fun s _ => ?_
            unfold qCell; ring
          linarith
  have hang_sum : (∑ i : Fin N, angularDiag hN q i *
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖hCell F G α β x b i.1 θ‖ ^ 2)) ≤
      b ^ 2 * ∑ i : Fin N, ∫ s in (0 : ℝ)..1, qCell hN q i s * (D ^ 2 - Evt i s) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      angular_cell_energy_le hN F G α β x D b hD hb hx hJ hq i
  have hcancel : (b ^ 2 * ∑ i : Fin N, ∫ s in (0 : ℝ)..1, qCell hN q i s * Evt i s) +
      (b ^ 2 * ∑ i : Fin N, ∫ s in (0 : ℝ)..1, qCell hN q i s * (D ^ 2 - Evt i s)) =
      D ^ 2 * b ^ 2 * totalWeightL hN q := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hq_c : ∀ i : Fin N, Continuous (qCell hN q i) := fun i =>
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    have hterm : ∀ i : Fin N,
        (∫ s in (0 : ℝ)..1, qCell hN q i s * Evt i s) +
        (∫ s in (0 : ℝ)..1, qCell hN q i s * (D ^ 2 - Evt i s)) =
        D ^ 2 * ∫ s in (0 : ℝ)..1, qCell hN q i s := fun i => by
      rw [← intervalIntegral.integral_add
            ((show Continuous (fun s => qCell hN q i s * Evt i s) from
              (hq_c i).mul (hEvt_cont i)).intervalIntegrable 0 1)
            ((show Continuous (fun s => qCell hN q i s * (D ^ 2 - Evt i s)) from
              (hq_c i).mul (continuous_const.sub (hEvt_cont i))).intervalIntegrable 0 1),
          ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => by ring
    simp_rw [hterm, ← Finset.mul_sum, sum_integral_qCell]
    ring
  linarith

/-! ## Section 5: Coordinatewise SDP lifting and the abstract Vector Lemma -/

/-- Lifting `angular_psd_of_witness` from real scalars to circle-averaged vector functions `hCell`. -/
lemma angular_psd_hCell {n N : ℕ} (hN : 2 ≤ N)
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (b : ℝ)
    (p A a : Fin N → ℝ) (q : Fin (N - 1) → ℝ)
    (ha_pos : ∀ i, 0 < a i)
    (ha_dom : ∀ i : Fin N,
      a i + (if h : 0 < i.1 then (q ⟨i.1 - 1, by omega⟩) ^ 2 / a ⟨i.1 - 1, by omega⟩ else 0) ≤
        p i + A i + qLeft q i + qRight q i) :
    0 ≤ (∑ j : Fin (N - 1), q j *
          ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖hCell F G α β x b (j.1 + 1) θ - hCell F G α β x b j.1 θ‖ ^ 2)) +
        ∑ i : Fin N, (p i + A i) *
          ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖hCell F G α β x b i.1 θ‖ ^ 2) := by
  have hN1 : 1 ≤ N := by omega
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpt : ∀ θ : ℝ, 0 ≤
      (∑ j : Fin (N - 1), q j * ‖hCell F G α β x b (j.1 + 1) θ - hCell F G α β x b j.1 θ‖ ^ 2) +
      ∑ i : Fin N, (p i + A i) * ‖hCell F G α β x b i.1 θ‖ ^ 2 := by
    intro θ
    have hsum_r : (∑ j : Fin (N - 1), q j * ‖hCell F G α β x b (j.1 + 1) θ - hCell F G α β x b j.1 θ‖ ^ 2) +
        ∑ i : Fin N, (p i + A i) * ‖hCell F G α β x b i.1 θ‖ ^ 2 =
        ∑ r : Fin n,
          (tridiagForm (fun i => p i + A i) q (fun i => (hCell F G α β x b i.1 θ r).re) +
           tridiagForm (fun i => p i + A i) q (fun i => (hCell F G α β x b i.1 θ r).im)) := by
      simp_rw [tridiagForm, euclidean_norm_sq_eq_sum_re_im, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun (i : Fin N) (r : Fin n) => _),
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 : ∑ j : Fin (N - 1),
          q j * (((hCell F G α β x b (j.1 + 1) θ - hCell F G α β x b j.1 θ) r).re ^ 2 +
                 ((hCell F G α β x b (j.1 + 1) θ - hCell F G α β x b j.1 θ) r).im ^ 2) =
          (∑ j : Fin (N - 1), q j * ((hCell F G α β x b (j.1 + 1) θ r).re - (hCell F G α β x b j.1 θ r).re) ^ 2) +
          (∑ j : Fin (N - 1), q j * ((hCell F G α β x b (j.1 + 1) θ r).im - (hCell F G α β x b j.1 θ r).im) ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by simp [PiLp.sub_apply]; ring
      have h2 : ∑ i : Fin N,
          (p i + A i) * ((hCell F G α β x b i.1 θ r).re ^ 2 + (hCell F G α β x b i.1 θ r).im ^ 2) =
          (∑ i : Fin N, (p i + A i) * (hCell F G α β x b i.1 θ r).re ^ 2) +
          (∑ i : Fin N, (p i + A i) * (hCell F G α β x b i.1 θ r).im ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, h2]; ring
    rw [hsum_r]
    exact Finset.sum_nonneg fun r _ =>
      add_nonneg (angular_psd_of_witness hN1 p A a q ha_pos ha_dom _)
        (angular_psd_of_witness hN1 p A a q ha_pos ha_dom _)
  have hcont1 : ∀ j : Fin (N - 1), Continuous (fun θ =>
      q j * ‖hCell F G α β x b (j.1 + 1) θ - hCell F G α β x b j.1 θ‖ ^ 2) := fun j =>
    continuous_const.mul (((continuous_hCell F G α β x b (j.1 + 1)).sub
      (continuous_hCell F G α β x b j.1)).norm.pow 2)
  have hcont2 : ∀ i : Fin N, Continuous (fun θ =>
      (p i + A i) * ‖hCell F G α β x b i.1 θ‖ ^ 2) := fun i =>
    continuous_const.mul ((continuous_hCell F G α β x b i.1).norm.pow 2)
  have hnn : 0 ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((∑ j : Fin (N - 1), q j * ‖hCell F G α β x b (j.1 + 1) θ - hCell F G α β x b j.1 θ‖ ^ 2) +
       ∑ i : Fin N, (p i + A i) * ‖hCell F G α β x b i.1 θ‖ ^ 2) :=
    mul_nonneg (inv_nonneg.mpr h2pi_pos.le) (intervalIntegral.integral_nonneg h2pi_pos.le fun θ _ => hpt θ)
  have hi1 : IntervalIntegrable (fun θ => ∑ j : Fin (N - 1),
      q j * ‖hCell F G α β x b (j.1 + 1) θ - hCell F G α β x b j.1 θ‖ ^ 2) volume 0 (2 * Real.pi) :=
    (continuous_sum_fin Finset.univ fun j _ => hcont1 j).intervalIntegrable 0 (2 * Real.pi)
  have hi2 : IntervalIntegrable (fun θ => ∑ i : Fin N,
      (p i + A i) * ‖hCell F G α β x b i.1 θ‖ ^ 2) volume 0 (2 * Real.pi) :=
    (continuous_sum_fin Finset.univ fun i _ => hcont2 i).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_finsetSum (fun j _ => (hcont1 j).intervalIntegrable 0 (2 * Real.pi)),
      intervalIntegral.integral_finsetSum (fun i _ => (hcont2 i).intervalIntegrable 0 (2 * Real.pi)),
      mul_add, Finset.mul_sum, Finset.mul_sum] at hnn
  have heq1 : ∑ j : Fin (N - 1), (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), q j * ‖hCell F G α β x b (j.1 + 1) θ - hCell F G α β x b j.1 θ‖ ^ 2 =
      ∑ j : Fin (N - 1), q j * ((2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖hCell F G α β x b (j.1 + 1) θ - hCell F G α β x b j.1 θ‖ ^ 2) := by
    refine Finset.sum_congr rfl fun j _ => by rw [intervalIntegral.integral_const_mul]; ring
  have heq2 : ∑ i : Fin N, (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (p i + A i) * ‖hCell F G α β x b i.1 θ‖ ^ 2 =
      ∑ i : Fin N, (p i + A i) * ((2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖hCell F G α β x b i.1 θ‖ ^ 2) := by
    refine Finset.sum_congr rfl fun i _ => by rw [intervalIntegral.integral_const_mul]; ring
  rw [heq1, heq2] at hnn
  exact hnn

/-- Lifting `radial_rank1_psd_of_witness` from real scalars to vectors `mCell`. -/
lemma radial_psd_mCell {n N : ℕ} (hN : 2 ≤ N)
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (b : ℝ)
    (p b_w g : Fin N → ℝ) (q : Fin (N - 1) → ℝ) (R : ℝ) (m_neg : Fin N)
    (hR : 0 < R)
    (hb_pos : ∀ i : Fin N, i ≠ m_neg → 0 < b_w i)
    (hb_neg : b_w m_neg < 0)
    (hb_dom : ∀ i : Fin N,
      b_w i + (if h : 0 < i.1 then (q ⟨i.1 - 1, by omega⟩) ^ 2 / b_w ⟨i.1 - 1, by omega⟩ else 0) ≤
        p i + qLeft q i + qRight q i)
    (hschur : 1 / R + ∑ i : Fin N, (g i) ^ 2 / b_w i ≤ 0) :
    let κ' : Fin N → ℝ := fun i =>
      g i - if h : 0 < i.1 then (q ⟨i.1 - 1, by omega⟩ / b_w ⟨i.1 - 1, by omega⟩) * g ⟨i.1 - 1, by omega⟩ else 0
    0 ≤ (∑ j : Fin (N - 1), q j * ‖mCell F G α β x b (j.1 + 1) - mCell F G α β x b j.1‖ ^ 2) +
        (∑ i : Fin N, p i * ‖mCell F G α β x b i.1‖ ^ 2) +
        R * ‖∑ i : Fin N, κ' i • mCell F G α β x b i.1‖ ^ 2 := by
  intro κ'
  have hN1 : 1 ≤ N := by omega
  have hsum_r :
      (∑ j : Fin (N - 1), q j * ‖mCell F G α β x b (j.1 + 1) - mCell F G α β x b j.1‖ ^ 2) +
      (∑ i : Fin N, p i * ‖mCell F G α β x b i.1‖ ^ 2) +
      R * ‖∑ i : Fin N, κ' i • mCell F G α β x b i.1‖ ^ 2 =
      ∑ r : Fin n,
        ((tridiagForm p q (fun i => (mCell F G α β x b i.1 r).re) +
            R * (∑ i : Fin N, κ' i * (mCell F G α β x b i.1 r).re) ^ 2) +
         (tridiagForm p q (fun i => (mCell F G α β x b i.1 r).im) +
            R * (∑ i : Fin N, κ' i * (mCell F G α β x b i.1 r).im) ^ 2)) := by
    simp_rw [tridiagForm, euclidean_norm_sq_eq_sum_re_im, Finset.mul_sum]
    rw [Finset.sum_comm,
        Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun (i : Fin N) (r : Fin n) => _),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h1 : ∑ j : Fin (N - 1),
        q j * (((mCell F G α β x b (j.1 + 1) - mCell F G α β x b j.1) r).re ^ 2 +
               ((mCell F G α β x b (j.1 + 1) - mCell F G α β x b j.1) r).im ^ 2) =
        (∑ j : Fin (N - 1), q j * ((mCell F G α β x b (j.1 + 1) r).re - (mCell F G α β x b j.1 r).re) ^ 2) +
        (∑ j : Fin (N - 1), q j * ((mCell F G α β x b (j.1 + 1) r).im - (mCell F G α β x b j.1 r).im) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by simp [PiLp.sub_apply]; ring
    have h2 : ∑ i : Fin N,
        p i * ((mCell F G α β x b i.1 r).re ^ 2 + (mCell F G α β x b i.1 r).im ^ 2) =
        (∑ i : Fin N, p i * (mCell F G α β x b i.1 r).re ^ 2) +
        (∑ i : Fin N, p i * (mCell F G α β x b i.1 r).im ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h3_re : ((∑ i : Fin N, κ' i • mCell F G α β x b i.1) r).re =
        ∑ i : Fin N, κ' i * (mCell F G α β x b i.1 r).re := by
      have heval : (∑ i : Fin N, κ' i • mCell F G α β x b i.1) r =
          ∑ i : Fin N, (κ' i • mCell F G α β x b i.1) r := by
        rw [← evalCoord_apply r, map_sum]; rfl
      rw [heval, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by
        simp [PiLp.smul_apply, Complex.real_smul]
    have h3_im : ((∑ i : Fin N, κ' i • mCell F G α β x b i.1) r).im =
        ∑ i : Fin N, κ' i * (mCell F G α β x b i.1 r).im := by
      have heval : (∑ i : Fin N, κ' i • mCell F G α β x b i.1) r =
          ∑ i : Fin N, (κ' i • mCell F G α β x b i.1) r := by
        rw [← evalCoord_apply r, map_sum]; rfl
      rw [heval, Complex.im_sum]
      refine Finset.sum_congr rfl fun i _ => by
        simp [PiLp.smul_apply, Complex.real_smul]
    rw [h1, h2, h3_re, h3_im]; ring
  rw [hsum_r]
  exact Finset.sum_nonneg fun r _ =>
    add_nonneg (radial_rank1_psd_of_witness hN1 p b_w g q R m_neg hR hb_pos hb_neg hb_dom hschur _)
      (radial_rank1_psd_of_witness hN1 p b_w g q R m_neg hR hb_pos hb_neg hb_dom hschur _)

/-- Splitting `∫_{Ioi 0} k(t) • m(t) dt = (∑_{i=0}^{N-1} ∫_{i b}^{(i+1) b} k • m) + ∫_{Ioi (N b)} k • m`. -/
private lemma integral_Ioi_split_cells {n N : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) {b : ℝ} (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), k t • mFlow F G α β x t =
      (∑ i : Fin N, ∫ t in ((i.1 : ℝ) * b)..(((i.1 : ℝ) + 1) * b), k t • mFlow F G α β x t) +
      ∫ t in Ioi ((N : ℝ) * b), k t • mFlow F G α β x t := by
  have hm_c : Continuous (fun t => k t • mFlow F G α β x t) :=
    continuous_k.smul (continuous_mFlow F G α β x)
  have hint_km : IntegrableOn (fun t => k t • mFlow F G α β x t) (Ioi (0 : ℝ)) := by
    refine (integrableOn_k.norm.mul_const ‖x‖).mono' hm_c.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_mFlow_le F G α β x t) (abs_nonneg _)
  have hT_nn : 0 ≤ (N : ℝ) * b := by positivity
  have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) ((N : ℝ) * b) ∪ Ioi ((N : ℝ) * b) :=
    (Set.Ioc_union_Ioi_eq_Ioi hT_nn).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) ((N : ℝ) * b)) (Ioi ((N : ℝ) * b)) :=
    Set.Ioc_disjoint_Ioi le_rfl
  have hsplit : ∫ t in Ioi (0 : ℝ), k t • mFlow F G α β x t =
      (∫ t in (0 : ℝ)..((N : ℝ) * b), k t • mFlow F G α β x t) +
      ∫ t in Ioi ((N : ℝ) * b), k t • mFlow F G α β x t := by
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
          (hint_km.mono_set Set.Ioc_subset_Ioi_self)
          (hint_km.mono_set (Set.Ioi_subset_Ioi hT_nn)),
        intervalIntegral.integral_of_le hT_nn]
  rw [hsplit]
  congr 1
  have hcells : ∑ i : Fin N, ∫ t in ((i.1 : ℝ) * b)..(((i.1 : ℝ) + 1) * b), k t • mFlow F G α β x t =
      ∫ t in (0 : ℝ)..((N : ℝ) * b), k t • mFlow F G α β x t := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (j : ℝ) * b)
      (f := fun t => k t • mFlow F G α β x t) (n := N)
      (fun j _ => hm_c.intervalIntegrable (μ := volume) _ _)
    rw [Nat.cast_zero, zero_mul] at hsum
    rw [← hsum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; push_cast; ring
  exact hcells.symm

/-- Abstract Vector Lemma: given ANY certified SDP + quadrature parameters `(p, q, A_lo, a_w, b_w, g_w,
    m_neg, R, V_bnd, err_κ, ε_bnd)` on `N` cells of width `b` with `N * b = 900` and `D = DConst`,
    if `‖x‖ = 1` and `J(E) ≤ DConst`, then `10⁻⁵ < ‖∫ t in Ioi 0, k t • mFlow F G α β x t‖`. -/
theorem vector_lemma_of_certificate {n N : ℕ} (hN : 2 ≤ N)
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (b : ℝ) (hb : 0 < b) (hNb : (N : ℝ) * b = 900)
    (hx : ‖x‖ = 1)
    (hJ : ∀ w : EuclideanSpace ℂ (Fin n),
      let E := F.1 * Matrix.diagonal α * F.1ᴴ - G.1 * Matrix.diagonal β * G.1ᴴ
      ‖toEuclideanLin E w‖ ^ 2 + ‖toEuclideanLin Eᴴ w‖ ^ 2 ≤ 2 * DConst ^ 2 * ‖w‖ ^ 2)
    (p A_lo a_w b_w g_w : Fin N → ℝ) (q : Fin (N - 1) → ℝ)
    (R V_bnd err_κ ε_bnd : ℝ) (m_neg : Fin N)
    (hq : ∀ j, 0 < q j)
    (hA_le : ∀ i, A_lo i ≤ angularDiag hN q i)
    (hR : 0 < R)
    (ha_pos : ∀ i, 0 < a_w i)
    (ha_dom : ∀ i : Fin N,
      a_w i + (if h : 0 < i.1 then (q ⟨i.1 - 1, by omega⟩) ^ 2 / a_w ⟨i.1 - 1, by omega⟩ else 0) ≤
        p i + A_lo i + qLeft q i + qRight q i)
    (hb_pos : ∀ i : Fin N, i ≠ m_neg → 0 < b_w i)
    (hb_neg : b_w m_neg < 0)
    (hb_dom : ∀ i : Fin N,
      b_w i + (if h : 0 < i.1 then (q ⟨i.1 - 1, by omega⟩) ^ 2 / b_w ⟨i.1 - 1, by omega⟩ else 0) ≤
        p i + qLeft q i + qRight q i)
    (hschur : 1 / R + ∑ i : Fin N, (g_w i) ^ 2 / b_w i ≤ 0)
    (hV : ∑ i : Fin N, ∫ t in ((i.1 : ℝ) * b)..(((i.1 : ℝ) + 1) * b), |kDeriv t| ≤ V_bnd)
    (hκ_err :
      let κ' : Fin N → ℝ := fun i =>
        g_w i - if h : 0 < i.1 then (q ⟨i.1 - 1, by omega⟩ / b_w ⟨i.1 - 1, by omega⟩) * g_w ⟨i.1 - 1, by omega⟩ else 0
      ∑ i : Fin N, |(f ((i.1 : ℝ) * b) - f (((i.1 : ℝ) + 1) * b)) - κ' i| ≤ err_κ)
    (hε : (1 : ℝ) / 10 ^ 5 + 1102 / 10 ^ 6 + (DConst * b ^ 2 / 8) * V_bnd + err_κ ≤ ε_bnd)
    (hΔ : (0 : ℝ) < -(∑ i : Fin N, p i) - R * ε_bnd ^ 2 -
      DConst ^ 2 * b ^ 2 * (totalWeightL hN q - (1 / 12 : ℝ) * ∑ i : Fin N, min (p i) 0)) :
    (1 : ℝ) / 10 ^ 5 < ‖∫ t in Ioi (0 : ℝ), k t • mFlow F G α β x t‖ := by
  by_contra hle
  push Not at hle
  let κ' : Fin N → ℝ := fun i =>
    g_w i - if h : 0 < i.1 then (q ⟨i.1 - 1, by omega⟩ / b_w ⟨i.1 - 1, by omega⟩) * g_w ⟨i.1 - 1, by omega⟩ else 0
  have htail : ‖∫ t in Ioi (900 : ℝ), k t • mFlow F G α β x t‖ ≤ 1102 / 10 ^ 6 :=
    (tail_bound (fun t _ => hasDerivAt_mFlow F G α β x t)
      (continuous_mtFlow F G α β x).continuousOn
      (fun t _ => by rw [← hx]; exact norm_mFlow_le F G α β x t)
      (fun t _ => norm_mtFlow_le F G α β x DConst DConst_pos.le hx hJ t)).2
  have hcell_cov : ‖(∑ i : Fin N, ∫ t in ((i.1 : ℝ) * b)..(((i.1 : ℝ) + 1) * b), k t • mFlow F G α β x t) -
      ∑ i : Fin N, (f ((i.1 : ℝ) * b) - f (((i.1 : ℝ) + 1) * b)) • mCell F G α β x b i.1‖ ≤
      (DConst * b ^ 2 / 8) * V_bnd := by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ i : Fin N, ((∫ t in ((i.1 : ℝ) * b)..(((i.1 : ℝ) + 1) * b), k t • mFlow F G α β x t) -
            (f ((i.1 : ℝ) * b) - f (((i.1 : ℝ) + 1) * b)) • mCell F G α β x b i.1)‖
        ≤ ∑ i : Fin N, ‖(∫ t in ((i.1 : ℝ) * b)..(((i.1 : ℝ) + 1) * b), k t • mFlow F G α β x t) -
            (f ((i.1 : ℝ) * b) - f (((i.1 : ℝ) + 1) * b)) • mCell F G α β x b i.1‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin N, (DConst * b ^ 2 / 8) *
            ∫ t in ((i.1 : ℝ) * b)..(((i.1 : ℝ) + 1) * b), |kDeriv t| := by
          refine Finset.sum_le_sum fun i _ => ?_
          have ha_nn : 0 ≤ (i.1 : ℝ) * b := by positivity
          have hab : (i.1 : ℝ) * b < ((i.1 : ℝ) + 1) * b := by linarith
          have hsub_len : ((i.1 : ℝ) + 1) * b - (i.1 : ℝ) * b = b := by ring
          have hk_int : ∫ t in ((i.1 : ℝ) * b)..(((i.1 : ℝ) + 1) * b), k t =
              f ((i.1 : ℝ) * b) - f (((i.1 : ℝ) + 1) * b) :=
            integral_k_eq_f_sub ha_nn hab.le
          have hcov := cell_mean_cov_bound hab DConst_pos.le
            (continuous_mFlow F G α β x).continuousOn
            (fun s _ t _ => norm_mFlow_sub_le F G α β x DConst DConst_pos.le hx hJ s t)
          rw [hsub_len, ← mCell_eq_interval_avg F G α β x hb i.1] at hcov
          have hsub_eq : ∫ t in ((i.1 : ℝ) * b)..(((i.1 : ℝ) + 1) * b),
              k t • (mFlow F G α β x t - mCell F G α β x b i.1) =
              (∫ t in ((i.1 : ℝ) * b)..(((i.1 : ℝ) + 1) * b), k t • mFlow F G α β x t) -
              (f ((i.1 : ℝ) * b) - f (((i.1 : ℝ) + 1) * b)) • mCell F G α β x b i.1 := by
            simp_rw [smul_sub]
            rw [intervalIntegral.integral_sub
                  ((show Continuous (fun t => k t • mFlow F G α β x t) from
                    continuous_k.smul (continuous_mFlow F G α β x)).intervalIntegrable _ _)
                  ((show Continuous (fun t => k t • mCell F G α β x b i.1) from
                    continuous_k.smul continuous_const).intervalIntegrable _ _),
                intervalIntegral.integral_smul_const, hk_int]
          rw [← hsub_eq]
          exact hcov
      _ = (DConst * b ^ 2 / 8) * ∑ i : Fin N, ∫ t in ((i.1 : ℝ) * b)..(((i.1 : ℝ) + 1) * b), |kDeriv t| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (DConst * b ^ 2 / 8) * V_bnd :=
          mul_le_mul_of_nonneg_left hV (by have := DConst_pos; positivity)
  have hmCell_le : ∀ i : Fin N, ‖mCell F G α β x b i.1‖ ≤ 1 := fun i => by
    unfold mCell
    calc ‖∫ s in (0 : ℝ)..1, mFlow F G α β x (b * ((i.1 : ℝ) + s))‖
        ≤ ∫ s in (0 : ℝ)..1, ‖mFlow F G α β x (b * ((i.1 : ℝ) + s))‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on zero_le_one
            ((continuous_mFlow_cell_s F G α β x b i.1).norm.intervalIntegrable 0 1)
            intervalIntegrable_const (fun s _ => by rw [← hx]; exact norm_mFlow_le F G α β x _)
      _ = 1 := by simp
  have hκ_diff : ‖(∑ i : Fin N, (f ((i.1 : ℝ) * b) - f (((i.1 : ℝ) + 1) * b)) • mCell F G α β x b i.1) -
      ∑ i : Fin N, κ' i • mCell F G α β x b i.1‖ ≤ err_κ := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i : Fin N, ‖(f ((i.1 : ℝ) * b) - f (((i.1 : ℝ) + 1) * b)) • mCell F G α β x b i.1 -
              κ' i • mCell F G α β x b i.1‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin N, |(f ((i.1 : ℝ) * b) - f (((i.1 : ℝ) + 1) * b)) - κ' i| := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← sub_smul, norm_smul, Real.norm_eq_abs]
          calc _ ≤ |(f ((i.1 : ℝ) * b) - f (((i.1 : ℝ) + 1) * b)) - κ' i| * 1 :=
                mul_le_mul_of_nonneg_left (hmCell_le i) (abs_nonneg _)
            _ = _ := mul_one _
      _ ≤ err_κ := hκ_err
  have hsum_κ_le : ‖∑ i : Fin N, κ' i • mCell F G α β x b i.1‖ ≤ ε_bnd := by
    set S_all := ∫ t in Ioi (0 : ℝ), k t • mFlow F G α β x t
    set S_cells := ∑ i : Fin N, ∫ t in ((i.1 : ℝ) * b)..(((i.1 : ℝ) + 1) * b), k t • mFlow F G α β x t
    set S_tail := ∫ t in Ioi ((N : ℝ) * b), k t • mFlow F G α β x t
    set S_mean := ∑ i : Fin N, (f ((i.1 : ℝ) * b) - f (((i.1 : ℝ) + 1) * b)) • mCell F G α β x b i.1
    set S_κ := ∑ i : Fin N, κ' i • mCell F G α β x b i.1
    have hsp : S_all = S_cells + S_tail := integral_Ioi_split_cells F G α β x hb
    have hdecomp : S_κ = S_all - S_tail - (S_cells - S_mean) - (S_mean - S_κ) := by
      rw [hsp]; abel
    have h1 : ‖S_κ‖ ≤ ‖S_all‖ + ‖S_tail‖ + ‖S_cells - S_mean‖ + ‖S_mean - S_κ‖ := by
      nth_rw 1 [hdecomp]
      have hn1 := norm_sub_le (S_all - S_tail - (S_cells - S_mean)) (S_mean - S_κ)
      have hn2 := norm_sub_le (S_all - S_tail) (S_cells - S_mean)
      have hn3 := norm_sub_le S_all S_tail
      linarith
    have htail' : ‖S_tail‖ ≤ 1102 / 10 ^ 6 := by
      dsimp only [S_tail]; rw [hNb]; exact htail
    linarith
  have hang := angular_psd_hCell hN F G α β x b p A_lo a_w q ha_pos ha_dom
  have hrad := radial_psd_mCell hN F G α β x b p b_w g_w q R m_neg hR hb_pos hb_neg hb_dom hschur
  have horth_i : ∀ i : Fin N,
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖vCell F G α β x b i.1 θ‖ ^ 2 =
      ‖mCell F G α β x b i.1‖ ^ 2 +
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖hCell F G α β x b i.1 θ‖ ^ 2 := fun i => by
    have h := circle_orthogonality (continuous_vCell F G α β x b i.1)
    dsimp only at h
    rw [circle_mean_vCell] at h
    exact h
  have horth_diff : ∀ j : Fin (N - 1),
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖vCell F G α β x b (j.1 + 1) θ - vCell F G α β x b j.1 θ‖ ^ 2 =
      ‖mCell F G α β x b (j.1 + 1) - mCell F G α β x b j.1‖ ^ 2 +
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖hCell F G α β x b (j.1 + 1) θ - hCell F G α β x b j.1 θ‖ ^ 2 := fun j => by
    have h := circle_orthogonality
      (show Continuous (fun θ => vCell F G α β x b (j.1 + 1) θ - vCell F G α β x b j.1 θ) from
        (continuous_vCell F G α β x b (j.1 + 1)).sub (continuous_vCell F G α β x b j.1))
    dsimp only at h
    have hmean_sub : (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (vCell F G α β x b (j.1 + 1) θ - vCell F G α β x b j.1 θ) =
        mCell F G α β x b (j.1 + 1) - mCell F G α β x b j.1 := by
      rw [intervalIntegral.integral_sub
            ((continuous_vCell F G α β x b (j.1 + 1)).intervalIntegrable 0 (2 * Real.pi))
            ((continuous_vCell F G α β x b j.1).intervalIntegrable 0 (2 * Real.pi)),
          smul_sub, circle_mean_vCell, circle_mean_vCell]
    rw [hmean_sub] at h
    have hsub_eq : ∀ θ : ℝ,
        vCell F G α β x b (j.1 + 1) θ - vCell F G α β x b j.1 θ -
          (mCell F G α β x b (j.1 + 1) - mCell F G α β x b j.1) =
        hCell F G α β x b (j.1 + 1) θ - hCell F G α β x b j.1 θ := fun θ => by
      unfold hCell; abel
    simp_rw [hsub_eq] at h
    exact h
  have hmerge :
      (∑ j : Fin (N - 1), q j *
        ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖vCell F G α β x b (j.1 + 1) θ - vCell F G α β x b j.1 θ‖ ^ 2)) +
      (∑ i : Fin N, A_lo i *
        ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖hCell F G α β x b i.1 θ‖ ^ 2)) +
      (∑ i : Fin N, p i *
        ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖vCell F G α β x b i.1 θ‖ ^ 2)) +
      R * ‖∑ i : Fin N, κ' i • mCell F G α β x b i.1‖ ^ 2 ≥ 0 := by
    have hq_eq : ∑ j : Fin (N - 1), q j *
        ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖vCell F G α β x b (j.1 + 1) θ - vCell F G α β x b j.1 θ‖ ^ 2) =
        (∑ j : Fin (N - 1), q j * ‖mCell F G α β x b (j.1 + 1) - mCell F G α β x b j.1‖ ^ 2) +
        (∑ j : Fin (N - 1), q j *
          ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖hCell F G α β x b (j.1 + 1) θ - hCell F G α β x b j.1 θ‖ ^ 2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by rw [horth_diff j]; ring
    have hp_eq : (∑ i : Fin N, A_lo i *
        ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖hCell F G α β x b i.1 θ‖ ^ 2)) +
        (∑ i : Fin N, p i *
        ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖vCell F G α β x b i.1 θ‖ ^ 2)) =
        (∑ i : Fin N, p i * ‖mCell F G α β x b i.1‖ ^ 2) +
        (∑ i : Fin N, (p i + A_lo i) *
          ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖hCell F G α β x b i.1 θ‖ ^ 2)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [horth_i i]; ring
    linarith
  have hAlo_le_A : ∑ i : Fin N, A_lo i *
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖hCell F G α β x b i.1 θ‖ ^ 2) ≤
      ∑ i : Fin N, angularDiag hN q i *
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖hCell F G α β x b i.1 θ‖ ^ 2) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hA_le i)
      (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _))
  have hE4 := discrete_energy_ineq hN F G α β x DConst b DConst_pos.le hb hx hJ hq
  have hp_upper : ∑ i : Fin N, p i *
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖vCell F G α β x b i.1 θ‖ ^ 2) ≤
      (∑ i : Fin N, p i) - (DConst ^ 2 * b ^ 2 / 12) * ∑ i : Fin N, min (p i) 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h3 := cell_norm_bounds F G α β x DConst b DConst_pos.le hb hx hJ i.1
    by_cases hpi : 0 ≤ p i
    · rw [min_eq_right hpi, mul_zero, sub_zero]
      nlinarith [h3.2]
    · push Not at hpi
      rw [min_eq_left hpi.le]
      nlinarith [h3.1]
  have hR_upper : R * ‖∑ i : Fin N, κ' i • mCell F G α β x b i.1‖ ^ 2 ≤ R * ε_bnd ^ 2 := by
    have hε_nn : 0 ≤ ε_bnd := le_trans (norm_nonneg _) hsum_κ_le
    have hsq : ‖∑ i : Fin N, κ' i • mCell F G α β x b i.1‖ ^ 2 ≤ ε_bnd ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (∑ i : Fin N, κ' i • mCell F G α β x b i.1)]) hsum_κ_le
    exact mul_le_mul_of_nonneg_left hsq hR.le
  linarith

end Sp07
