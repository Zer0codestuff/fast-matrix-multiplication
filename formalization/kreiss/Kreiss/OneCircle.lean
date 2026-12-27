import Kreiss.Rational

noncomputable section
namespace Kreiss
open Polynomial Metric
open scoped ENNReal NNReal Topology
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

theorem coeff_gen {P Q : ℂ[X]} (hq : Regular Q) (A : B) (φ : B →L[ℂ] ℂ)
    (he : ∀ w : ℂ, ‖w‖ ≤ 1 → rat P Q w = φ (gen A w)) (k : ℕ) :
    coeff (rat P Q) k = φ (A^k) := by
  have ha := ((hq.rat_diff P).hasFPowerSeriesOnBall (R := 1) zero_lt_one).hasFPowerSeriesAt
  have hb := (φ.comp_hasFPowerSeriesOnBall
    (hasFPowerSeriesOnBall_inverse_one_sub_smul ℂ A)).hasFPowerSeriesAt
  have hh := ha.eq_formalMultilinearSeries_of_eventually hb (by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with w hw
    exact he w (mem_ball_zero_iff.mp hw).le)
  rw [coeff_eq_cauchy, show (1:ℝ) = ((1:ℝ≥0):ℝ) from rfl,hh]
  change φ (ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (A^k) (fun _ => 1)) = _
  simp

theorem circleMax_pos [Nontrivial B] {A : B} {R : ℝ} (hr : 0 < R)
    (hs : spectralRadius ℂ A < ENNReal.ofReal R) : 0 < circleMax A R := by
  have hz := Complex.norm_of_nonneg hr.le
  have he : spectralRadius ℂ A < ‖(R:ℂ)‖ₑ := by rwa [← ofReal_norm,hz]
  exact (norm_pos_iff.mpr (spectrum.isUnit_resolvent.mp
    (spectrum.mem_resolventSet_of_spectralRadius_lt he)).ne_zero).trans_le (circleMax_bound hs hz)

theorem gen_bound {A : B} {R : ℝ} (hr : 0 < R) (hs : spectralRadius ℂ A < ENNReal.ofReal R)
    {w : ℂ} (hw : ‖w‖ = 1) :
    ‖gen ((R:ℂ)⁻¹ • A) w‖ ≤ R * circleMax A R := by
  have he : ‖w * (R:ℂ)⁻¹‖ = R⁻¹ := by rw [norm_mul,hw,norm_inv,Complex.norm_of_nonneg hr.le,one_mul]
  have hw0 : w * (R:ℂ)⁻¹ ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; positivity)
  have hz : ‖(w * (R:ℂ)⁻¹)⁻¹‖ = R := by rw [norm_inv,he,inv_inv]
  rw [gen, smul_smul, inverse_eq A hw0, norm_smul,hz]
  exact mul_le_mul_of_nonneg_left (circleMax_bound hs hz) hr.le

/-- Any scalar consequence `D` of the uniform gap transfers to the operator. -/
theorem long_circle_of {A : B} {n k : ℕ} (h : Annihilated A n) (hn : 2 ≤ n) (hk : n ≤ k)
    (hs : spectralRadius ℂ A < ENNReal.ofReal (outerRadius k)) {D : ℝ}
    (hD : ∀ c : ℝ, 1/(16*(n:ℝ)) ≤ n - 1/2 - (k+1/2:ℝ)*c → c ≤ D / Cstar (k+1)) :
    ‖A^k‖ ≤ D * kappa A k := by
  rcases subsingleton_or_nontrivial B with hB|hB
  · have hh : circleMax A (outerRadius k) = 0 := by
      have hR := outerRadius_gt (by omega : 0 < k)
      have he : ((fun z : ℂ => ‖resolvent A z‖) '' sphere 0 (outerRadius k)) = {0} := by
        ext t
        constructor
        · rintro ⟨z,_,rfl⟩
          simp [Subsingleton.elim (resolvent A z) 0]
        · intro ht
          exact ⟨outerRadius k,mem_sphere_zero_iff_norm.mpr (Complex.norm_of_nonneg (by linarith)),
            by dsimp only; rw [Subsingleton.elim (resolvent A (outerRadius k:ℂ)) 0,norm_zero,Set.mem_singleton_iff.mp ht]⟩
      rw [circleMax,he,csSup_singleton]
    simp [Subsingleton.elim (A^k) 0,kappa,hh]
  have hk0 : 0 < k := by omega
  have hk' : (0:ℝ) < k := by positivity
  let R := outerRadius k
  have hr : 0 < R := zero_lt_one.trans (outerRadius_gt hk0)
  have hm := circleMax_pos hr hs
  let M := R * circleMax A R
  have hM : 0 < M := mul_pos hr hm
  obtain ⟨φ,hφ,hφ'⟩ := exists_dual_vector'' ℂ (A^k)
  change φ (A^k) = (‖A^k‖:ℂ) at hφ'
  let ψ := (M:ℂ)⁻¹ • φ
  obtain ⟨P,Q,hp,hd,hq,he⟩ := rational_gen h ψ hr hs
  have hg (w : ℂ) (hw : ‖w‖ = 1) : ‖rat P Q w‖ ≤ 1 := by
    rw [he _ hw.le,show ∀ x, ψ x = (M:ℂ)⁻¹ • φ x from fun x => rfl,
      norm_smul,norm_inv,Complex.norm_of_nonneg hM.le,inv_mul_le_iff₀ hM,mul_one]
    exact (φ.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hφ).trans (gen_bound hr hs hw))
  have hh := hD _ (scalar_gap hn hk hp hd hq hg)
  rw [coeff_gen hq _ ψ he,show ∀ x, ψ x = (M:ℂ)⁻¹ • φ x from fun x => rfl,
    smul_pow,map_smul,hφ',norm_smul,norm_smul,norm_pow,norm_inv,norm_inv,
    Complex.norm_of_nonneg hM.le,Complex.norm_of_nonneg hr.le,
    Complex.norm_of_nonneg (norm_nonneg (A^k)),inv_pow,inv_mul_le_iff₀ hM,inv_mul_le_iff₀ (pow_pos hr k)] at hh
  refine hh.trans_eq ?_
  have hC : Cstar (k+1) = R^(k+1) * k := by
    unfold R outerRadius
    rw [Cstar_succ,div_pow,pow_succ (k:ℝ)]
    field_simp
  rw [hC,kappa]
  unfold M
  rw [pow_succ]
  field_simp
  exact mul_comm _ _

theorem long_circle {A : B} {n k : ℕ} (h : Annihilated A n) (hn : 2 ≤ n) (hk : n ≤ k)
    (hs : spectralRadius ℂ A < ENNReal.ofReal (outerRadius k)) :
    ‖A^k‖ ≤ (Cstar n - delta n) * kappa A k :=
  long_circle_of h hn hk hs fun _ hc => scalar_arithmetic hn hk hc

theorem theorem_2_algebra {n : ℕ} (hn : 2 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (A : B), Annihilated A n → ∀ k : ℕ, 1 ≤ k →
      spectralRadius ℂ A < ENNReal.ofReal (outerRadius k) →
      (k ≤ n-1 → ‖A^k‖ ≤ Cstar (k+1)*kappa A k) ∧
      (n ≤ k → ‖A^k‖ ≤ (Cstar n - δ)*kappa A k) :=
  ⟨delta n, delta_pos hn, fun A h _ hk hs =>
    ⟨fun _ => theorem_2_short A hk hs, fun hnk => long_circle h hn hnk hs⟩⟩

theorem theorem_2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {n : ℕ} (hn : 2 ≤ n) (dim : Module.finrank ℂ E = n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (A : E →L[ℂ] E) (k : ℕ), 1 ≤ k →
      spectralRadius ℂ A < ENNReal.ofReal (outerRadius k) →
      (k ≤ n-1 → ‖A^k‖ ≤ Cstar (k+1)*kappa A k) ∧
      (n ≤ k → ‖A^k‖ ≤ (Cstar n - δ)*kappa A k) := by
  let := FiniteDimensional.completeSpace ℂ E
  obtain ⟨δ,hδ,hh⟩ := theorem_2_algebra (B := E →L[ℂ] E) hn
  exact ⟨δ,hδ,fun A => hh A (dim ▸ finite_annihilated A)⟩
end Kreiss
