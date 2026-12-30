import SecantEndpoint.BlockSVD
import SecantEndpoint.Matching
import Mathlib.Analysis.Matrix.Normed

noncomputable section
namespace SecantEndpoint
open SecantThreshold
open Matrix Finset
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.Elementwise

variable {n : ℕ} {E : Type} [Fintype E]

/-- Potential for simultaneous congruence by a bank-preserving change of basis. -/
def scalePotential (A : E → Matrix (Fin n) (Fin n) ℂ) (g : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (1 / 2 : ℝ) * (density (fun e => g * A e * gᵀ)).trace.re - 2 * Real.log ‖g.det‖

lemma isClosed_blockDiag (bank : Fin n → Fin 3) :
    IsClosed {g : Matrix (Fin n) (Fin n) ℂ | IsBlockDiag bank g} := by
  have heq : {g : Matrix (Fin n) (Fin n) ℂ | IsBlockDiag bank g} =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : bank i ≠ bank j), {g | g i j = 0} := by
    ext g
    simp [IsBlockDiag]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (continuous_id.matrix_elem i j) continuous_const

lemma compact_of_scale_cap {K : Set (Matrix (Fin n) (Fin n) ℂ)} (hK : IsClosed K)
    {t : ℝ} (ht : 0 ≤ t)
    (hcap : ∀ g ∈ K, gᴴ * g ≤ ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) :
    IsCompact K := by
  apply Metric.isCompact_of_isClosed_isBounded hK
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨t, fun g hg => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff ht]
  intro i j
  have hdiag := (Matrix.le_iff.mp (hcap g hg)).diag_nonneg (i := j)
  have hre := (Complex.nonneg_iff.mp hdiag).1
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Complex.sub_re, Complex.ofReal_re, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum] at hre
  have hsum : ∑ k : Fin n, ‖g k j‖ ^ 2 ≤ t ^ 2 := by
    have heq : ∑ k : Fin n, (star (g k j) * g k j).re = ∑ k : Fin n, ‖g k j‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    exact heq ▸ sub_nonneg.mp hre
  apply le_of_sq_le_sq _ ht
  exact (Finset.single_le_sum (f := fun k => ‖g k j‖ ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i)).trans hsum

lemma compact_block_unitaries (bank : Fin n → Fin 3) :
    IsCompact {g : Matrix (Fin n) (Fin n) ℂ | IsBlockDiag bank g ∧ gᴴ * g = 1} := by
  have hclosed : IsClosed {g : Matrix (Fin n) (Fin n) ℂ | gᴴ * g = 1} :=
    isClosed_eq (continuous_id.matrix_conjTranspose.mul continuous_id) continuous_const
  refine compact_of_scale_cap ((isClosed_blockDiag bank).inter hclosed) zero_le_one fun g hg => ?_
  simp [hg.2]

lemma compact_invertible_block_cap (bank : Fin n → Fin 3) {t : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    IsCompact {g : Matrix (Fin n) (Fin n) ℂ | IsBlockDiag bank g ∧
      gᴴ * g ≤ ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧ c ≤ ‖g.det‖} := by
  have h2 : IsClosed {g : Matrix (Fin n) (Fin n) ℂ |
      gᴴ * g ≤ ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)} :=
    isClosed_le (continuous_id.matrix_conjTranspose.mul continuous_id) continuous_const
  have h3 : IsClosed {g : Matrix (Fin n) (Fin n) ℂ | c ≤ ‖g.det‖} :=
    isClosed_le continuous_const continuous_id.matrix_det.norm
  exact compact_of_scale_cap ((isClosed_blockDiag bank).inter (h2.inter h3)) ht
    (fun _ hg => hg.2.1)

end SecantEndpoint
