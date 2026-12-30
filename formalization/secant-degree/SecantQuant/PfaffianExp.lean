import SecantQuant.PfaffianSquares

noncomputable section
namespace SecantQuant
open Finset Matrix
open scoped Classical ComplexOrder

/-- Exterior exponential Pfaffian volume bound (Section 4, unconditional):
for any skew-symmetric `S : Matrix (Fin N) (Fin N) ℂ`,
`sum_{A ⊆ univ} |pfaffian S A|^2 <= exp (||S||_F^2 / 2)`. -/
theorem sum_sq_pfaffian_le_exp {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ} (hS : Sᵀ = -S) :
    ∑ A : Finset (Fin N), ‖pfaffian S A‖ ^ 2 ≤
      Real.exp ((∑ i : Fin N, ∑ j : Fin N, ‖S i j‖ ^ 2) / 2) := by
  have hH_psd : (Sᴴ * S).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self S
  have hH_herm := hH_psd.isHermitian
  -- Compute det (1 + Sᴴ * S) = ∏ i, (1 + λ_i) via spectral decomposition
  have hdet_prod : (1 + Sᴴ * S).det = ∏ i : Fin N, ((1 + hH_herm.eigenvalues i : ℝ) : ℂ) := by
    have hspec := hH_herm.spectral_theorem
    set U := hH_herm.eigenvectorUnitary
    set D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH_herm.eigenvalues)
    have h1_conj : (1 : Matrix (Fin N) (Fin N) ℂ) =
        (U : Matrix (Fin N) (Fin N) ℂ) * 1 * (star U : Matrix (Fin N) (Fin N) ℂ) := by
      rw [Matrix.mul_one, ← Unitary.coe_star, Unitary.coe_mul_star_self]
    have hsum_conj : 1 + Sᴴ * S =
        (U : Matrix (Fin N) (Fin N) ℂ) * (1 + D) * (star U : Matrix (Fin N) (Fin N) ℂ) := by
      conv_lhs => rw [h1_conj, hspec]
      simp only [Unitary.conjStarAlgAut_apply]
      rw [Matrix.mul_add, Matrix.add_mul]
    have hdetU : ((U : Matrix (Fin N) (Fin N) ℂ)).det * ((star U : Matrix (Fin N) (Fin N) ℂ)).det = 1 := by
      rw [← Matrix.det_mul, ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.det_one]
    have hdiag : (1 : Matrix (Fin N) (Fin N) ℂ) + D =
        Matrix.diagonal fun i => ((1 + hH_herm.eigenvalues i : ℝ) : ℂ) := by
      ext i j; simp [D, Matrix.one_apply, Matrix.diagonal_apply]
      split_ifs <;> simp
    rw [hsum_conj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdetU, one_mul, hdiag,
      Matrix.det_diagonal]
  have htr_eq : ∑ i : Fin N, hH_herm.eigenvalues i = ∑ i : Fin N, ∑ j : Fin N, ‖S i j‖ ^ 2 := by
    have h1 : (Sᴴ * S).trace.re = ∑ i : Fin N, hH_herm.eigenvalues i := by
      rw [hH_herm.trace_eq_sum_eigenvalues]; simp [Complex.re_sum]
    rw [← h1]
    unfold Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hdet_le : (1 + Sᴴ * S).det.re ≤ Real.exp (∑ i : Fin N, ∑ j : Fin N, ‖S i j‖ ^ 2) := by
    rw [hdet_prod, ← Complex.ofReal_prod, Complex.ofReal_re, ← htr_eq, Real.exp_sum]
    have hprod_le : ∀ s : Finset (Fin N),
        ∏ i ∈ s, (1 + hH_herm.eigenvalues i) ≤ ∏ i ∈ s, Real.exp (hH_herm.eigenvalues i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (by linarith [Real.add_one_le_exp (hH_herm.eigenvalues a)]) ih
          (Finset.prod_nonneg fun i _ => by linarith [hH_psd.eigenvalues_nonneg i])
          (Real.exp_pos _).le
    exact hprod_le Finset.univ
  have hsq_le : (∑ A : Finset (Fin N), ‖pfaffian S A‖ ^ 2) ^ 2 ≤
      (Real.exp ((∑ i : Fin N, ∑ j : Fin N, ‖S i j‖ ^ 2) / 2)) ^ 2 := by
    rw [sum_sq_pfaffian_sq_eq_det hS, ← Real.exp_natCast_mul]
    have hmul2 : (2 : ℕ) * ((∑ i : Fin N, ∑ j : Fin N, ‖S i j‖ ^ 2) / 2) =
        ∑ i : Fin N, ∑ j : Fin N, ‖S i j‖ ^ 2 := by push_cast; ring
    rw [hmul2]
    exact hdet_le
  have hnn1 : 0 ≤ ∑ A : Finset (Fin N), ‖pfaffian S A‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn2 : 0 ≤ Real.exp ((∑ i : Fin N, ∑ j : Fin N, ‖S i j‖ ^ 2) / 2) := (Real.exp_pos _).le
  nlinarith

end SecantQuant
