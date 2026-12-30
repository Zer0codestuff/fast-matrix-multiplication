import Mathlib.LinearAlgebra.Matrix.SchurComplement
import SecantEndpoint.ScaleBasic

noncomputable section
namespace SecantEndpoint
open Matrix Finset Module SecantDegree SecantThreshold Filter Topology
open scoped Classical ComplexOrder MatrixOrder

section CongruenceScaling
variable {n : ℕ} {E : Type} [Fintype E]
set_option maxHeartbeats 1400000 in
/-- A rank-one perturbation in each bank enforces the density cap at a minimizer. -/
theorem scalePotential_min_density {bank : Fin n → Fin 3} (A : E → Matrix (Fin n) (Fin n) ℂ)
    (hskew : ∀ e, (A e)ᵀ = -A e) (hpair : ∀ e, PairSupported bank (A e))
    {t : ℝ} {g : Matrix (Fin n) (Fin n) ℂ} (hg_unit : IsUnit g)
    (hg_blk : IsBlockDiag bank g)
    (hg_cap : gᴴ * g ≤ ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
    (hg_global : ∀ g' : Matrix (Fin n) (Fin n) ℂ,
      IsUnit g' → IsBlockDiag bank g' → g'ᴴ * g' ≤ ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) →
      scalePotential A g ≤ scalePotential A g') :
    density (fun e => g * A e * gᵀ) ≤ (1 : Matrix (Fin n) (Fin n) ℂ) := by
    let S := fun e => g * A e * gᵀ
    let D := density S
    have hD_le1 : D ≤ (1 : Matrix (Fin n) (Fin n) ℂ) := by
      have hD_blk : IsBlockDiag bank D := density_isBlockDiag S fun e =>
        congruence_pairSupported hg_blk (hpair e)
      have hD_herm : D.IsHermitian := by
        unfold D density; simp [IsHermitian, conjTranspose_sum, conjTranspose_mul]
      -- It suffices to prove Re(v* D v) <= ||v||^2 for every unit vector v supported in a single bank!
      have hsingle_bank (b : Fin 3) (v : Fin n → ℂ) (hv_supp : ∀ i, bank i ≠ b → v i = 0)
          (hv_unit : (star v ⬝ᵥ v).re = 1) :
          (star v ⬝ᵥ (D *ᵥ v)).re ≤ 1 := by
        have hv_dot : star v ⬝ᵥ v = 1 := by
          have him : (star v ⬝ᵥ v).im = 0 := by
            unfold dotProduct; rw [Complex.im_sum]
            exact Finset.sum_eq_zero fun i _ => by
              rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
          exact Complex.ext (by simpa using hv_unit) (by simpa using him)
        let H : Matrix (Fin n) (Fin n) ℂ := vecMulVec v (star v)
        have hH_blk : IsBlockDiag bank H := by
          intro i j hne
          by_cases hi : bank i = b
          · have hj : bank j ≠ b := by rw [← hi]; exact hne.symm
            simp [H, vecMulVec_apply, hv_supp j hj]
          · simp [H, vecMulVec_apply, hv_supp i hi]
        have hH_herm : Hᴴ = H := by
          ext i j; simp [H, conjTranspose_apply, vecMulVec_apply, mul_comm]
        have hH_sq : H * H = H := by
          ext i j
          simp only [H, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
          calc ∑ k : Fin n, v i * star (v k) * (v k * star (v j))
              = v i * (∑ k : Fin n, star (v k) * v k) * star (v j) := by
                rw [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun k _ => by ring
            _ = v i * star (v j) := by change v i * (star v ⬝ᵥ v) * star (v j) = _; rw [hv_dot, mul_one]
        -- For u ∈ (0, 1/2], M(u) = 1 - u • H is block-diagonal, invertible (det = 1 - u),
        -- and M(u)ᴴ M(u) <= 1, so F(M(u) * g) >= F(g)!
        have hderiv (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) :
            (1 / 2 : ℝ) * (density (fun e => (1 - (u : ℂ) • H) * S e * (1 - (u : ℂ) • H)ᵀ)).trace.re -
              (1 / 2 : ℝ) * D.trace.re ≥ 2 * Real.log (1 - u) := by
          let M := (1 : Matrix (Fin n) (Fin n) ℂ) - (u : ℂ) • H
          have hM_blk : IsBlockDiag bank M := fun i j hne => by
            simp [M, isBlockDiag_one bank i j hne, hH_blk i j hne]
          have hM_herm : Mᴴ = M := by
            simp [M, conjTranspose_sub, conjTranspose_smul, hH_herm]
          have hM_det : M.det = ((1 - u : ℝ) : ℂ) := by
            have hM : M = 1 + vecMulVec ((-(u : ℂ)) • v) (star v) := by
              ext i j
              simp only [M, H, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Pi.smul_apply,
                smul_eq_mul, vecMulVec_apply]
              ring
            rw [hM, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow,
              dotProduct_smul, hv_dot, smul_eq_mul, mul_one, Complex.ofReal_sub, Complex.ofReal_one,
              sub_eq_add_neg]
          have hM_unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr
            (isUnit_iff_ne_zero.mpr (by rw [hM_det]; exact Complex.ofReal_ne_zero.mpr (by linarith)))
          have hMg_cap : (M * g)ᴴ * (M * g) ≤ ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
            have hM2_le : Mᴴ * M ≤ (1 : Matrix (Fin n) (Fin n) ℂ) := by
              rw [hM_herm, Matrix.le_iff]
              have hdiff : (1 : Matrix (Fin n) (Fin n) ℂ) - M * M = (((2 * u - u ^ 2 : ℝ) : ℂ)) • H := by
                simp only [M, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
                  Matrix.smul_mul, Matrix.mul_smul, hH_sq]
                ext i j; simp; push_cast; ring
              rw [hdiff]
              have hHpsd : H.PosSemidef := posSemidef_vecMulVec_self_star v
              have hc_nn : (0 : ℝ) ≤ 2 * u - u ^ 2 := by nlinarith
              exact hHpsd.smul (by exact_mod_cast hc_nn)
            have h1 : (M * g)ᴴ * (M * g) ≤ gᴴ * g := by
              rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ M g]
              have h := (Matrix.le_iff.mp hM2_le).conjTranspose_mul_mul_same g
              rw [Matrix.le_iff]
              simpa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using h
            exact h1.trans hg_cap
          have hmin_le := hg_global (M * g) (hM_unit.mul hg_unit) (isBlockDiag_mul hM_blk hg_blk) hMg_cap
          unfold scalePotential at hmin_le
          have hS_eq : (fun e => (M * g) * A e * (M * g)ᵀ) = fun e => M * S e * Mᵀ := by
            ext e i j; simp [S, Matrix.transpose_mul, Matrix.mul_assoc]
          rw [hS_eq] at hmin_le
          have hlog_eq : Real.log ‖(M * g).det‖ = Real.log (1 - u) + Real.log ‖g.det‖ := by
            rw [det_mul, norm_mul, hM_det, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
            exact Real.log_mul (by linarith) (norm_pos_iff.mpr (isUnit_iff_ne_zero.mp
              ((Matrix.isUnit_iff_isUnit_det _).mp hg_unit))).ne'
          rw [hlog_eq] at hmin_le
          linarith
        have hS_skew : ∀ e, (S e)ᵀ = -S e := fun e => by
          simp [S, Matrix.transpose_mul, hskew e, Matrix.mul_assoc]
        -- Expand trace((1 - u H) S_e (1 - u H)ᵀ ((1 - u H) S_e (1 - u H)ᵀ)ᴴ) as a polynomial in u.
        let Y : E → Matrix (Fin n) (Fin n) ℂ := fun e => H * S e + S e * Hᵀ
        let Z : E → Matrix (Fin n) (Fin n) ℂ := fun e => H * S e * Hᵀ
        let c₂ : ℝ := ∑ e : E, (S e * (Z e)ᴴ + Y e * (Y e)ᴴ + Z e * (S e)ᴴ).trace.re
        let c₃ : ℝ := ∑ e : E, (Y e * (Z e)ᴴ + Z e * (Y e)ᴴ).trace.re
        let c₄ : ℝ := ∑ e : E, (Z e * (Z e)ᴴ).trace.re
        let C₂ : ℝ := |c₂| + |c₃| + |c₄|
        have hC₂_nn : 0 ≤ C₂ := by positivity
        have hlin_term :
            ∑ e : E, (S e * (Y e)ᴴ + Y e * (S e)ᴴ).trace.re = 4 * (star v ⬝ᵥ (D *ᵥ v)).re := by
          have htr_pair (e : E) :
              (S e * (Y e)ᴴ + Y e * (S e)ᴴ).trace.re = 4 * (H * (S e * (S e)ᴴ)).trace.re := by
            have hconj : (S e * (Y e)ᴴ).trace = star ((Y e * (S e)ᴴ).trace) := by
              rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
            have hsum_re : (S e * (Y e)ᴴ + Y e * (S e)ᴴ).trace.re = 2 * (Y e * (S e)ᴴ).trace.re := by
              rw [trace_add, Complex.add_re, hconj, Complex.star_def, Complex.conj_re]; ring
            have hSHT : (S e * Hᵀ * (S e)ᴴ).trace = (H * (S e * (S e)ᴴ)).trace := by
              rw [← trace_transpose]
              have htrans : (S e * Hᵀ * (S e)ᴴ)ᵀ = (S e)ᴴ * (H * S e) := by
                have hShT : ((S e)ᴴ)ᵀ = -(S e)ᴴ := by
                  have h := congrArg (fun M => Mᴴ) (hS_skew e)
                  rw [conjTranspose_neg] at h
                  exact h
                rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hShT, hS_skew e]
                simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
              rw [htrans, trace_mul_comm, Matrix.mul_assoc]
            have hY : (Y e * (S e)ᴴ).trace = 2 * (H * (S e * (S e)ᴴ)).trace := by
              dsimp only [Y]
              rw [Matrix.add_mul, trace_add, Matrix.mul_assoc H (S e) (S e)ᴴ, hSHT]
              ring
            rw [hsum_re, hY, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
            ring
          calc ∑ e : E, (S e * (Y e)ᴴ + Y e * (S e)ᴴ).trace.re
              = ∑ e : E, 4 * (H * (S e * (S e)ᴴ)).trace.re := Finset.sum_congr rfl fun e _ => htr_pair e
            _ = 4 * (H * D).trace.re := by
                rw [← Finset.mul_sum]
                congr 1
                unfold D density
                rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
            _ = 4 * (star v ⬝ᵥ (D *ᵥ v)).re := by
                congr 1
                have hHD : (H * D).trace = star v ⬝ᵥ (D *ᵥ v) := by
                  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, H, vecMulVec_apply,
                    dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
                rw [hHD]
        have hexpand (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) :
            (density (fun e => (1 - (u : ℂ) • H) * S e * (1 - (u : ℂ) • H)ᵀ)).trace.re ≤
              D.trace.re - 4 * u * (star v ⬝ᵥ (D *ᵥ v)).re + C₂ * u ^ 2 := by
          have hterm (e : E) :
              let T := (1 - (u : ℂ) • H) * S e * (1 - (u : ℂ) • H)ᵀ
              (T * Tᴴ).trace.re =
                (S e * (S e)ᴴ).trace.re
                - u * (S e * (Y e)ᴴ + Y e * (S e)ᴴ).trace.re
                + u ^ 2 * (S e * (Z e)ᴴ + Y e * (Y e)ᴴ + Z e * (S e)ᴴ).trace.re
                - u ^ 3 * (Y e * (Z e)ᴴ + Z e * (Y e)ᴴ).trace.re
                + u ^ 4 * (Z e * (Z e)ᴴ).trace.re := by
            intro T
            have hT : T = S e - (u : ℂ) • Y e + ((u : ℂ) ^ 2) • Z e := by
              dsimp only [T, Y, Z]
              simp only [transpose_sub, transpose_one, transpose_smul, Matrix.sub_mul,
                Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
              ext i j
              simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
              ring
            have hTh : Tᴴ = (S e)ᴴ - (u : ℂ) • (Y e)ᴴ + ((u : ℂ) ^ 2) • (Z e)ᴴ := by
              rw [hT, conjTranspose_add, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul]
              have hsu : star (u : ℂ) = (u : ℂ) := Complex.conj_ofReal u
              have hsu2 : star ((u : ℂ) ^ 2) = (u : ℂ) ^ 2 := by rw [star_pow, hsu]
              rw [hsu, hsu2]
            have hmul : T * Tᴴ =
                S e * (S e)ᴴ
                - (u : ℂ) • (S e * (Y e)ᴴ + Y e * (S e)ᴴ)
                + ((u : ℂ) ^ 2) • (S e * (Z e)ᴴ + Y e * (Y e)ᴴ + Z e * (S e)ᴴ)
                - ((u : ℂ) ^ 3) • (Y e * (Z e)ᴴ + Z e * (Y e)ᴴ)
                + ((u : ℂ) ^ 4) • (Z e * (Z e)ᴴ) := by
              rw [hTh, hT]
              simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
                Matrix.smul_mul, Matrix.mul_smul]
              ext i j
              simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
              ring
            rw [hmul]
            have hre_ofReal (r : ℝ) (M : Matrix (Fin n) (Fin n) ℂ) :
                (((r : ℂ) • M).trace).re = r * M.trace.re := by
              rw [trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, sub_zero]
            rw [trace_add, trace_sub, trace_add, trace_sub, Complex.add_re, Complex.sub_re,
              Complex.add_re, Complex.sub_re]
            have h2 : ((u : ℂ) ^ 2) = ((u ^ 2 : ℝ) : ℂ) := by push_cast; rfl
            have h3 : ((u : ℂ) ^ 3) = ((u ^ 3 : ℝ) : ℂ) := by push_cast; rfl
            have h4 : ((u : ℂ) ^ 4) = ((u ^ 4 : ℝ) : ℂ) := by push_cast; rfl
            rw [h2, h3, h4, hre_ofReal, hre_ofReal, hre_ofReal, hre_ofReal]
          have hsum_eq :
              (density (fun e => (1 - (u : ℂ) • H) * S e * (1 - (u : ℂ) • H)ᵀ)).trace.re =
                D.trace.re - 4 * u * (star v ⬝ᵥ (D *ᵥ v)).re + u ^ 2 * c₂ - u ^ 3 * c₃ + u ^ 4 * c₄ := by
            unfold density
            rw [trace_sum, Complex.re_sum]
            calc ∑ e : E, (((1 - (u : ℂ) • H) * S e * (1 - (u : ℂ) • H)ᵀ) *
                    ((1 - (u : ℂ) • H) * S e * (1 - (u : ℂ) • H)ᵀ)ᴴ).trace.re
                = ∑ e : E, ((S e * (S e)ᴴ).trace.re
                    - u * (S e * (Y e)ᴴ + Y e * (S e)ᴴ).trace.re
                    + u ^ 2 * (S e * (Z e)ᴴ + Y e * (Y e)ᴴ + Z e * (S e)ᴴ).trace.re
                    - u ^ 3 * (Y e * (Z e)ᴴ + Z e * (Y e)ᴴ).trace.re
                    + u ^ 4 * (Z e * (Z e)ᴴ).trace.re) :=
                  Finset.sum_congr rfl fun e _ => hterm e
              _ = (∑ e : E, (S e * (S e)ᴴ).trace.re)
                  - u * (∑ e : E, (S e * (Y e)ᴴ + Y e * (S e)ᴴ).trace.re)
                  + u ^ 2 * c₂ - u ^ 3 * c₃ + u ^ 4 * c₄ := by
                  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                    c₂, c₃, c₄]
              _ = D.trace.re - 4 * u * (star v ⬝ᵥ (D *ᵥ v)).re + u ^ 2 * c₂ - u ^ 3 * c₃ + u ^ 4 * c₄ := by
                  rw [hlin_term]
                  have hDtr : ∑ e : E, (S e * (S e)ᴴ).trace.re = D.trace.re := by
                    unfold D density; rw [trace_sum, Complex.re_sum]
                  rw [hDtr]; ring
          rw [hsum_eq]
          have h2 : u ^ 2 * c₂ ≤ u ^ 2 * |c₂| := mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg u)
          have h3 : -(u ^ 3 * c₃) ≤ u ^ 2 * |c₃| := by
            have h3a : -(u ^ 3 * c₃) ≤ u ^ 3 * |c₃| := by
              nlinarith [neg_le_abs c₃, pow_nonneg hu0.le 3]
            have hu32 : u ^ 3 ≤ u ^ 2 := by nlinarith
            nlinarith [abs_nonneg c₃]
          have h4 : u ^ 4 * c₄ ≤ u ^ 2 * |c₄| := by
            have h4a : u ^ 4 * c₄ ≤ u ^ 4 * |c₄| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
            have hu42 : u ^ 4 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by decide)
            nlinarith [abs_nonneg c₄]
          dsimp only [C₂]
          linarith
        -- Combine `hderiv`, `hexpand`, and `log(1 - u) >= -u - 2 * u^2` to conclude `Re(v* D v) <= 1`.
        by_contra! hgt
        set δ' : ℝ := (star v ⬝ᵥ (D *ᵥ v)).re - 1
        have hδ'_pos : 0 < δ' := by unfold δ'; linarith
        let u : ℝ := min (1 / 2) (δ' / (4 + C₂ + 1))
        have hu0 : 0 < u := lt_min (by norm_num) (div_pos hδ'_pos (by linarith))
        have hu1 : u ≤ 1 / 2 := min_le_left _ _
        have hu2 : u ≤ δ' / (4 + C₂ + 1) := min_le_right _ _
        have hlog_lb : -u - 2 * u ^ 2 ≤ Real.log (1 - u) := by
          have h1u : 0 < 1 - u := by linarith
          have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
          rw [Real.log_inv] at hinv
          have hfrac : (1 - u)⁻¹ - 1 ≤ u + 2 * u ^ 2 := by
            have h1 : (1 - u) * ((1 - u)⁻¹ - 1) = u := by field_simp [h1u.ne']; ring
            have h2 : u ≤ (1 - u) * (u + 2 * u ^ 2) := by nlinarith
            have h3 : (1 - u) * ((1 - u)⁻¹ - 1) ≤ (1 - u) * (u + 2 * u ^ 2) := by linarith
            exact le_of_mul_le_mul_left h3 h1u
          linarith
        have hd := hderiv u hu0 hu1
        have he := hexpand u hu0 hu1
        have hu_bound : (4 + C₂ / 2) * u < 2 * δ' := by
          have hmul : u * (4 + C₂ + 1) ≤ δ' := (le_div_iff₀ (by linarith)).mp hu2
          nlinarith
        have hcomb : 2 * u * δ' ≤ (4 + C₂ / 2) * u ^ 2 := by
          unfold δ'; linarith
        have hdiv : 2 * δ' ≤ (4 + C₂ / 2) * u := by
          have : u * (2 * δ') ≤ u * ((4 + C₂ / 2) * u) := by linarith
          exact le_of_mul_le_mul_left this hu0
        linarith
      -- Assemble `hsingle_bank` across the 3 banks using block-diagonality of `D`.
      rw [Matrix.le_iff]
      have h1D_herm : ((1 : Matrix (Fin n) (Fin n) ℂ) - D).IsHermitian :=
        Matrix.isHermitian_one.sub hD_herm
      apply PosSemidef.of_dotProduct_mulVec_nonneg h1D_herm
      · intro x
        have him : (star x ⬝ᵥ (((1 : Matrix (Fin n) (Fin n) ℂ) - D) *ᵥ x)).im = 0 :=
          h1D_herm.im_star_dotProduct_mulVec_self x
        apply Complex.nonneg_iff.mpr
        refine ⟨?_, by simp [him]⟩
        rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg]
        let xb : Fin 3 → Fin n → ℂ := fun b i => if bank i = b then x i else 0
        have hnorm_split : (star x ⬝ᵥ x).re = ∑ b : Fin 3, (star (xb b) ⬝ᵥ xb b).re := by
          simp only [dotProduct, Complex.re_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single (bank i)]
          · simp [xb]
          · intro b _ hb; simp [xb, hb.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hD_split : (star x ⬝ᵥ (D *ᵥ x)).re = ∑ b : Fin 3, (star (xb b) ⬝ᵥ (D *ᵥ xb b)).re := by
          have heq : star x ⬝ᵥ (D *ᵥ x) = ∑ b : Fin 3, star (xb b) ⬝ᵥ (D *ᵥ xb b) := by
            simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hij : bank i = bank j
            · rw [Finset.sum_eq_single (bank i)]
              · simp [xb, hij]
              · intro b _ hb; simp [xb, hb.symm]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · rw [hD_blk i j hij]
              simp
          rw [heq, Complex.re_sum]
        rw [hnorm_split, hD_split]
        refine Finset.sum_le_sum fun b _ => ?_
        set r : ℝ := (star (xb b) ⬝ᵥ xb b).re
        have hr_eq : r = ∑ i : Fin n, ‖xb b i‖ ^ 2 := by
          simp only [r, dotProduct, Complex.re_sum, Pi.star_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        have hr_nn : 0 ≤ r := by rw [hr_eq]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
        rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
        · have hxb0 : xb b = 0 := by
            ext i
            have hle : ‖xb b i‖ ^ 2 ≤ 0 := by
              have h1 := Finset.single_le_sum (fun j _ => sq_nonneg ‖xb b j‖) (Finset.mem_univ i)
              linarith
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
          simp [hxb0, ← hr0]
        · let c : ℝ := (Real.sqrt r)⁻¹
          have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hr_pos)
          have hc_sq : c ^ 2 * r = 1 := by
            unfold c
            rw [inv_pow, Real.sq_sqrt hr_pos.le, inv_mul_cancel₀ hr_pos.ne']
          let v : Fin n → ℂ := (c : ℂ) • xb b
          have hv_supp : ∀ i, bank i ≠ b → v i = 0 := fun i hi => by simp [v, xb, hi]
          have hv_unit : (star v ⬝ᵥ v).re = 1 := by
            have hdot : star v ⬝ᵥ v = ((c ^ 2 : ℝ) : ℂ) * (star (xb b) ⬝ᵥ xb b) := by
              simp only [v, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
                Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by push_cast; ring
            rw [hdot, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            exact hc_sq
          have h1 := hsingle_bank b v hv_supp hv_unit
          have hDv : (star v ⬝ᵥ (D *ᵥ v)).re = c ^ 2 * (star (xb b) ⬝ᵥ (D *ᵥ xb b)).re := by
            have hdot : star v ⬝ᵥ (D *ᵥ v) = ((c ^ 2 : ℝ) : ℂ) * (star (xb b) ⬝ᵥ (D *ᵥ xb b)) := by
              simp only [v, dotProduct, mulVec, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
                star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              refine Finset.sum_congr rfl fun j _ => by push_cast; ring
            rw [hdot, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          rw [hDv] at h1
          have h2 : r * (c ^ 2 * (star (xb b) ⬝ᵥ (D *ᵥ xb b)).re) ≤ r * 1 :=
            mul_le_mul_of_nonneg_left h1 hr_pos.le
          have h3 : r * (c ^ 2 * (star (xb b) ⬝ᵥ (D *ᵥ xb b)).re) = (star (xb b) ⬝ᵥ (D *ᵥ xb b)).re := by
            calc r * (c ^ 2 * (star (xb b) ⬝ᵥ (D *ᵥ xb b)).re)
                = (c ^ 2 * r) * (star (xb b) ⬝ᵥ (D *ᵥ xb b)).re := by ring
              _ = (star (xb b) ⬝ᵥ (D *ᵥ xb b)).re := by rw [hc_sq, one_mul]
          linarith
    exact hD_le1

end CongruenceScaling
end SecantEndpoint
