import SecantQuant.Potential
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace SecantQuant
open Finset Matrix
open scoped Classical ComplexOrder

/-- Greedy orthogonal row-scan Gram determinant lower bound (Section 4, unconditional):
if rows `v 0, ..., v (r - 1) : Fin N -> ℂ` each have `L^2` distance at least `τ >= 0` from the
span of earlier rows, then the Gram matrix `B * Bᴴ` (`B i j = v i j`) satisfies
`τ ^ (2 * r) <= ((B * Bᴴ).det).re`. -/
theorem gram_det_ge_of_orth_dist {r N : ℕ} (B : Matrix (Fin r) (Fin N) ℂ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hdist : ∀ (k : Fin r) (c : Fin k.val → ℂ),
      τ ^ 2 ≤ ∑ j : Fin N, ‖B k j - ∑ a : Fin k.val, c a * B ⟨a.val, lt_trans a.isLt k.isLt⟩ j‖ ^ 2) :
    τ ^ (2 * r) ≤ (B * Bᴴ).det.re := by
  induction r with
  | zero => simp
  | succ r ih =>
    -- Split B into first r rows B0 and last row v := B (Fin.last r)
    let B0 : Matrix (Fin r) (Fin N) ℂ := Matrix.of fun i j => B i.castSucc j
    let v : Fin N → ℂ := fun j => B (Fin.last r) j
    have hIH : τ ^ (2 * r) ≤ (B0 * B0ᴴ).det.re := by
      refine ih B0 fun k c => ?_
      have h := hdist k.castSucc c
      simpa [B0] using h
    -- If τ = 0, LHS = 0 <= det(B * Bᴴ).re since B * Bᴴ is PSD!
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · rw [zero_pow (by omega)]
      have hpsd : (B * Bᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose B
      exact (Complex.nonneg_iff.mp hpsd.det_nonneg).1
    · -- For τ > 0, (B0 * B0ᴴ).det.re >= τ^(2*r) > 0, so B0 * B0ᴴ is invertible!
      have hdet0_pos : 0 < (B0 * B0ᴴ).det.re := lt_of_lt_of_le (pow_pos hτ_pos _) hIH
      have hdet0_ne : (B0 * B0ᴴ).det ≠ 0 := fun h => by rw [h, Complex.zero_re] at hdet0_pos; linarith
      let _ : Invertible (B0 * B0ᴴ) := Matrix.invertibleOfIsUnitDet (B0 * B0ᴴ) (isUnit_iff_ne_zero.mpr hdet0_ne)
      -- Express B * Bᴴ as block matrix [[B0 * B0ᴴ, u], [uᴴ, ‖v‖^2]] via finSumFinEquiv
      let u : Fin r → ℂ := fun i => ∑ j : Fin N, B0 i j * star (v j)
      let G_blk : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) ℂ :=
        Matrix.fromBlocks (B0 * B0ᴴ) (Matrix.of fun i _ => u i) (Matrix.of fun _ j => star (u j))
          (Matrix.of fun _ _ => ∑ j : Fin N, v j * star (v j))
      have hG_eq : (B * Bᴴ).det = G_blk.det := by
        have hsub : G_blk = (B * Bᴴ).submatrix finSumFinEquiv finSumFinEquiv := by
          ext x y
          have hlast (i : Fin 1) : finSumFinEquiv (Sum.inr i : Fin r ⊕ Fin 1) = Fin.last r := by
            rw [Subsingleton.elim i 0]; rfl
          have hcast (i : Fin r) : finSumFinEquiv (Sum.inl i : Fin r ⊕ Fin 1) = i.castSucc := rfl
          rcases x with i | i <;> rcases y with j | j <;>
            simp only [G_blk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
              Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, u, B0, v, Matrix.submatrix_apply, Matrix.of_apply,
              Matrix.mul_apply, Matrix.conjTranspose_apply, hcast, hlast, star_sum, star_mul', star_star]
          exact sum_congr rfl fun _ _ => mul_comm _ _
        rw [hsub, Matrix.det_submatrix_equiv_self]
      rw [hG_eq]
      unfold G_blk
      rw [Matrix.det_fromBlocks₁₁]
      -- Compute the 1x1 Schur complement entry: ‖v‖^2 - star u ⬝ᵥ ((B0 * B0ᴴ)⁻¹ *ᵥ u) = ‖v - ∑ c_a B0_a‖^2!
      set Ginv : Matrix (Fin r) (Fin r) ℂ := ⅟(B0 * B0ᴴ)
      set dVec : Fin r → ℂ := Ginv *ᵥ u
      have hGd : (B0 * B0ᴴ) *ᵥ dVec = u := by
        simp only [dVec, Ginv, Matrix.mulVec_mulVec, mul_invOf_self, Matrix.one_mulVec]
      let cVec : Fin r → ℂ := fun a => star (dVec a)
      let w : Fin N → ℂ := fun j => ∑ a : Fin r, cVec a * B0 a j
      have hschur_eq :
          ((Matrix.of fun (_ _ : Fin 1) => ∑ j : Fin N, v j * star (v j)) -
            (Matrix.of fun (_ : Fin 1) (j : Fin r) => star (u j)) * Ginv *
            (Matrix.of fun (i : Fin r) (_ : Fin 1) => u i)).det =
          ((∑ j : Fin N, ‖v j - w j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.det_fin_one]
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
        -- Expand ∑ j, ‖v j - w j‖^2 = ∑ j, (v j - w j) * star (v j - w j)
        have hnorm_exp : ((∑ j : Fin N, ‖v j - w j‖ ^ 2 : ℝ) : ℂ) =
            (∑ j : Fin N, v j * star (v j)) - (∑ j : Fin N, v j * star (w j)) -
              (∑ j : Fin N, w j * star (v j)) + (∑ j : Fin N, w j * star (w j)) := by
          push_cast
          have hpt : ∀ j : Fin N, ((‖v j - w j‖ : ℂ) ^ 2) =
              v j * star (v j) - v j * star (w j) - w j * star (v j) + w j * star (w j) := by
            intro j
            have h1 : ((‖v j - w j‖ ^ 2 : ℝ) : ℂ) = (v j - w j) * star (v j - w j) := by
              rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            rw [← Complex.ofReal_pow, h1, star_sub]
            ring
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hww : ∑ j : Fin N, w j * star (w j) = ∑ j : Fin N, w j * star (v j) := by
          have h1 : ∑ j : Fin N, w j * star (w j) =
              ∑ a : Fin r, cVec a * ((B0 * B0ᴴ) *ᵥ dVec) a := by
            simp only [w, star_sum, star_mul', cVec, star_star]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply]
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
          have h2 : ∑ j : Fin N, w j * star (v j) = ∑ a : Fin r, cVec a * u a := by
            simp only [w, u, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
          rw [h1, hGd, h2]
        have hvw : ∑ j : Fin N, v j * star (w j) =
            ∑ i : Fin r, ∑ k : Fin r, star (u k) * Ginv k i * u i := by
          have h1 : ∑ j : Fin N, v j * star (w j) = ∑ a : Fin r, star (u a) * dVec a := by
            simp only [w, u, star_sum, star_mul', cVec, star_star, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
          rw [h1]
          simp only [dVec, Matrix.mulVec, dotProduct, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
        rw [hnorm_exp, hww, sub_add_cancel, hvw]
      rw [hschur_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have hdist_r : τ ^ 2 ≤ ∑ j : Fin N, ‖v j - w j‖ ^ 2 := by
        have h := hdist (Fin.last r) cVec
        convert h using 1
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 2
      calc
        τ ^ (2 * (r + 1)) = τ ^ (2 * r) * τ ^ 2 := by ring
        _ ≤ (B0 * B0ᴴ).det.re * (∑ j : Fin N, ‖v j - w j‖ ^ 2) :=
          mul_le_mul hIH hdist_r (sq_nonneg τ) hdet0_pos.le

end SecantQuant
