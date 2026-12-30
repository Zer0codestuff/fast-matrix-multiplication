import SecantEndpoint.ScaleBasic

noncomputable section
namespace SecantEndpoint
open Matrix Finset Module SecantDegree SecantThreshold Filter Topology
open scoped Classical ComplexOrder MatrixOrder

section CongruenceScaling
variable {n : ℕ} {E : Type} [Fintype E]
/-- The determinant cutoff discards only points with potential strictly
above the value at the identity. -/
theorem scalePotential_min (bank : Fin n → Fin 3) (A : E → Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) (ht : 1 ≤ t) :
      ∃ g : Matrix (Fin n) (Fin n) ℂ,
        IsUnit g ∧ IsBlockDiag bank g ∧ gᴴ * g ≤ ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧
        (∀ g' : Matrix (Fin n) (Fin n) ℂ,
          IsUnit g' → IsBlockDiag bank g' → g'ᴴ * g' ≤ ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) →
          scalePotential A g ≤ scalePotential A g') := by
    let F1 := scalePotential A 1
    let c₀ : ℝ := Real.exp (-(F1 / 2))
    have hc₀_pos : 0 < c₀ := Real.exp_pos _
    let K : Set (Matrix (Fin n) (Fin n) ℂ) :=
      {g | IsBlockDiag bank g ∧ gᴴ * g ≤ ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧ c₀ ≤ ‖g.det‖}
    have h1_mem : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ K := by
      refine ⟨isBlockDiag_one bank, ?_, ?_⟩
      · rw [conjTranspose_one, Matrix.one_mul, Matrix.le_iff]
        have heq : ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - 1 =
            Matrix.diagonal fun _ => (((t ^ 2 - 1 : ℝ) : ℂ)) := by
          ext i j; by_cases h : i = j <;> simp [h]
        rw [heq]
        refine PosSemidef.diagonal fun _ => ?_
        apply Complex.nonneg_iff.mpr
        rw [Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨by nlinarith, rfl⟩
      · rw [det_one, norm_one]
        -- Need exp(-(F1/2)) <= 1, i.e., F1 >= 0!
        have hF1_nn : 0 ≤ F1 := by
          unfold F1 scalePotential
          rw [det_one, norm_one, Real.log_one, mul_zero, sub_zero]
          refine mul_nonneg (by norm_num) ?_
          unfold density; rw [trace_sum, Complex.re_sum]
          exact Finset.sum_nonneg fun e _ =>
            (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose _).trace_nonneg).1
        exact Real.exp_le_one_iff.mpr (by linarith)
    have hK_compact : IsCompact K :=
      compact_invertible_block_cap bank (zero_le_one.trans ht) c₀
    have hF_cont : ContinuousOn (scalePotential A) K := by
      unfold scalePotential
      refine ContinuousOn.sub ?_ ?_
      · refine Continuous.continuousOn ?_
        refine continuous_const.mul (Complex.continuous_re.comp ?_)
        unfold density
        apply Continuous.matrix_trace
        refine continuous_finsetSum _ fun e _ => ?_
        have hSe : Continuous (fun g : Matrix (Fin n) (Fin n) ℂ => g * A e * gᵀ) :=
          (continuous_id.mul continuous_const).mul continuous_id.matrix_transpose
        exact hSe.mul hSe.matrix_conjTranspose
      · refine ContinuousOn.mul continuousOn_const ?_
        refine ContinuousOn.log continuous_id.matrix_det.norm.continuousOn fun g hg => ?_
        exact (lt_of_lt_of_le hc₀_pos hg.2.2).ne'
    obtain ⟨g, hg_mem, hg_min⟩ := hK_compact.exists_isMinOn ⟨1, h1_mem⟩ hF_cont
    have hg_unit : IsUnit g := (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp (lt_of_lt_of_le hc₀_pos hg_mem.2.2).ne'))
    have hg_global : ∀ g' : Matrix (Fin n) (Fin n) ℂ,
        IsUnit g' → IsBlockDiag bank g' → g'ᴴ * g' ≤ ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) →
        scalePotential A g ≤ scalePotential A g' := by
      intro g' hg'_unit hg'_blk hg'_cap
      by_cases hc : c₀ ≤ ‖g'.det‖
      · exact hg_min ⟨hg'_blk, hg'_cap, hc⟩
      · -- If ‖g'.det‖ < c₀ = exp(-F1/2), then -2 log ‖g'.det‖ > F1 >= F(g)!
        have hlt : ‖g'.det‖ < c₀ := not_le.mp hc
        have hdet_pos : 0 < ‖g'.det‖ := norm_pos_iff.mpr
          (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hg'_unit))
        have hlog : Real.log ‖g'.det‖ < -(F1 / 2) := by
          have := Real.log_lt_log hdet_pos hlt
          rwa [Real.log_exp] at this
        have htr_nn : 0 ≤ (density (fun e => g' * A e * g'ᵀ)).trace.re := by
          unfold density; rw [trace_sum, Complex.re_sum]
          exact Finset.sum_nonneg fun e _ =>
            (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose _).trace_nonneg).1
        have hFg1 : scalePotential A g ≤ F1 := hg_min h1_mem
        unfold scalePotential at hFg1 ⊢
        linarith
    exact ⟨g, hg_unit, hg_mem.1, hg_mem.2.1, hg_global⟩

end CongruenceScaling
end SecantEndpoint
