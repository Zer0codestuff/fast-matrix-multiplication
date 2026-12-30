import SecantCubic.BlowupMatching
import SecantCubic.SymmetricDoubling
import SecantCubic.BlowupPath

/-!
# Section 9: Full Substitution Lemma, Hall Matchings, Contractions, and Symmetric Doubling

Unconditional formalization of Section 9 of the manuscript:
1. **Unconditional Full Substitution Lemma** (`full_substitution`):
   If `A_1, ..., A_l in M_h(ℂ)` has `u(A) = h` (every subspace `U ⊆ ℂ^h` satisfies
   `dim U <= dim (sum_j A_j U)`), then there exist `t >= 1` and `Z_1, ..., Z_l in M_t(ℂ)` such
   that `sum_j A_j ⊗ Z_j` is invertible.
   Proved unconditionally via the span of terminal kernel blocks + `SecantThreshold.maximal_compression`
   + the cyclic division algebra divisibility theorem `maxBlowupRank_dvd`.
2. **Hall perfect matching** (`hall_matching_of_no_shrunk`):
   Under any invertible left/right base changes `P, Q`, `u(A) = h` implies Hall's marriage
   condition on the union of supports, yielding a perfect matching `π` with positive entry mass.
3. **Determinant contraction identity** (`contractionDetPoly_multilinear_coeff` and `full_substitution_of_contraction`):
   Exact expansion of the multilinear coefficient of `∏ y_s` in
   `det(∑_s y_s • (A_{j_s} ⊗ E_{u_s, v_s}))` as the alternating `h`-tensor contraction on each
   group, plus specialization yielding invertible `∑ A_j ⊗ Z_j`.
4. **Symmetric doubling and direct sums** (`symmetric_doubling_rank`, `direct_sum_skew_rank`):
   Replacing `Z_j` by symmetric `T_j = [[0, Z_j], [Z_j^T, 0]]` produces skew `∑ S_j ⊗ T_j`
   of rank `>= 2*h*t`, and `m`-fold direct sums achieve rank `>= h * (2*t*m)` on common
   physical dimension `D = 2*t*m`.
-/

noncomputable section

namespace SecantCubic

open Finset Matrix Module MvPolynomial
open scoped Kronecker Classical

section FullSubstitutionCore

variable {h l : ℕ}

/-- **Unconditional Full Substitution Lemma (Section 9)**:
If `A : Fin l -> Matrix (Fin h) (Fin h) ℂ` has no shrunk subspace (`u(A) = h`), then there exist
`t >= 1` and `Z : Fin l -> Matrix (Fin t) (Fin t) ℂ` such that `det(∑ j, A j ⊗ Z j) ≠ 0`! -/
theorem full_substitution (A : Fin l → Matrix (Fin h) (Fin h) ℂ) (hns : NoShrunkSubspace A) :
    ∃ (t : ℕ) (_ : 1 ≤ t) (Z : Fin l → Matrix (Fin t) (Fin t) ℂ), (blowup A Z).det ≠ 0 := by
  -- Induct on `s = 0, 1, ..., h` to get `t >= 1` with `s * t <= maxBlowupRank A t`!
  have hstep : ∀ s ≤ h, ∃ (t : ℕ), 1 ≤ t ∧ s * t ≤ maxBlowupRank A t := by
    intro s
    induction s with
    | zero => intro _; exact ⟨1, le_rfl, Nat.zero_le _⟩
    | succ s ih =>
      intro hsh
      obtain ⟨t, ht, hst⟩ := ih (by omega)
      -- By `maxBlowupRank_dvd ht A`, `maxBlowupRank A t` is a multiple of `t`!
      by_cases hgt : s * t < maxBlowupRank A t
      · obtain ⟨q, hq⟩ := maxBlowupRank_dvd ht A
        have hqs : s + 1 ≤ q := by nlinarith
        exact ⟨t, ht, by rw [hq]; nlinarith⟩
      · have heq : maxBlowupRank A t = s * t := le_antisymm (not_lt.mp hgt) hst
        obtain ⟨Z_B, hZ_B⟩ := exists_blowup_maxRank (t := t) A
        let B := blowup A Z_B
        have hBrk : B.rank < h * t := by
          change (blowup A Z_B).rank < h * t
          rw [hZ_B, heq]
          exact Nat.mul_lt_mul_of_pos_right (by omega) ht
        obtain ⟨j₀, a₀, b₀, L, w, hw_ker, hnotmem⟩ :=
          terminal_escape A hns Z_B hBrk
        let v : Fin h × Fin t → ℂ := fun s => w (⟨L.N - 1, Nat.sub_lt L.hN one_pos⟩, s)
        -- Define perturbation `E` placing `A j₀ ⊗ single a₀ b₀` in top-right corner `(0, N - 1)`!
        let lastN : Fin L.N := ⟨L.N - 1, Nat.sub_lt L.hN one_pos⟩
        let zeroN : Fin L.N := ⟨0, L.hN⟩
        let Z_E (j : Fin l) : Matrix (Fin L.N × Fin t) (Fin L.N × Fin t) ℂ :=
          if j = j₀ then Matrix.single (zeroN, a₀) (lastN, b₀) 1 else 0
        let E : Matrix (Fin L.N × (Fin h × Fin t)) (Fin L.N × (Fin h × Fin t)) ℂ :=
          Matrix.of fun ⟨p, i, a⟩ ⟨q, k', b⟩ => ∑ j : Fin l, A j i k' * Z_E j (p, a) (q, b)
        -- `E *ᵥ w ∉ L.mat.mulVecLin.range` (its `0`-th block is `(A j₀ ⊗ single a₀ b₀) *ᵥ v ∉ range B`)!
        have hEw_not : E *ᵥ w ∉ L.mat.mulVecLin.range := by
          rintro ⟨u, hu⟩
          apply hnotmem
          have h0 := L.first_block_mem_range u
          have heq0 : (fun s => (L.mat *ᵥ u) (zeroN, s)) = (A j₀ ⊗ₖ Matrix.single a₀ b₀ (1 : ℂ)) *ᵥ v := by
            funext ⟨i, a⟩
            have h1 := congrFun hu (zeroN, i, a)
            rw [mulVecLin_apply] at h1
            rw [h1]
            simp only [E, mulVec, dotProduct, Fintype.sum_prod_type, of_apply, kronecker_apply,
              Matrix.single]
            rw [Finset.sum_eq_single lastN]
            · refine sum_congr rfl fun k' _ => sum_congr rfl fun b' _ => ?_
              have hlast : w (lastN, k', b') = v (k', b') := rfl
              rw [hlast]
              rw [Finset.sum_eq_single j₀]
              · simp [Z_E, Matrix.single]
              · intro j _ hj; simp [Z_E, hj]
              · intro hm; exact (hm (mem_univ _)).elim
            · intro q _ hq
              refine sum_eq_zero fun k' _ => sum_eq_zero fun b' _ => ?_
              have hz : (∑ j : Fin l, A j i k' * Z_E j (zeroN, a) (q, b')) = 0 :=
                sum_eq_zero fun j _ => by
                  by_cases hj : j = j₀
                  · subst hj; simp [Z_E, Matrix.single, hq.symm]
                  · simp [Z_E, hj]
              rw [hz, zero_mul]
            · intro hm; exact (hm (mem_univ _)).elim
          change (A j₀ ⊗ₖ Matrix.single a₀ b₀ (1 : ℂ)) *ᵥ v ∈ B.mulVecLin.range
          rw [← heq0]
          exact h0
        -- By contrapositive of `SecantThreshold.maximal_compression`, `∃ λ, rank(L.mat + λ • E) > rank(L.mat)`!
        have hex_lam : ∃ lam : ℂ, L.mat.rank < (L.mat + lam • E).rank := by
          by_contra hall; push Not at hall
          exact hEw_not (SecantThreshold.maximal_compression L.mat E hall w hw_ker)
        obtain ⟨lam, hlam⟩ := hex_lam
        -- Identify `L.mat + lam • E` with `blowup A Z_new` on `Fin (L.N * t)`!
        let eNT : Fin (L.N * t) ≃ Fin L.N × Fin t := finProdFinEquiv.symm
        let Z_new (j : Fin l) : Matrix (Fin (L.N * t)) (Fin (L.N * t)) ℂ :=
          (L.Z j + lam • Z_E j).submatrix eNT eNT
        let ePerm : Fin L.N × (Fin h × Fin t) ≃ Fin h × Fin (L.N * t) :=
          { toFun := fun ⟨p, i, a⟩ => (i, eNT.symm (p, a))
            invFun := fun ⟨i, r⟩ => ((eNT r).1, i, (eNT r).2)
            left_inv := fun ⟨p, i, a⟩ => by simp
            right_inv := fun ⟨i, r⟩ => by simp }
        have hblow_sub : (blowup A Z_new).submatrix ePerm ePerm = L.mat + lam • E := by
          ext ⟨p, i, a⟩ ⟨q, k', b⟩
          simp only [submatrix_apply, blowup, Z_new, ePerm, Equiv.coe_fn_mk, Matrix.sum_apply,
            kronecker_apply, Equiv.apply_symm_apply, Matrix.add_apply, Matrix.smul_apply,
            smul_eq_mul, LowerTriBlowup.mat, E, of_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine sum_congr rfl fun j _ => by ring
        have hnew_rk : s * (L.N * t) < maxBlowupRank A (L.N * t) := by
          have h1 : (L.mat + lam • E).rank = (blowup A Z_new).rank := by
            rw [← hblow_sub, rank_submatrix]
          have h2 : L.N * (s * t) ≤ L.mat.rank := by
            have := L.rank_ge
            rwa [show B.rank = s * t by change (blowup A Z_B).rank = s * t; rw [hZ_B, heq]] at this
          have h3 : (blowup A Z_new).rank ≤ maxBlowupRank A (L.N * t) :=
            blowup_rank_le_max A Z_new
          have h4 : s * (L.N * t) = L.N * (s * t) := by ring
          omega
        -- Now apply `maxBlowupRank_dvd` at `t' = L.N * t` to jump to `(s + 1) * (L.N * t)`!
        have hNt : 1 ≤ L.N * t := Nat.mul_pos L.hN ht
        obtain ⟨q, hq⟩ := maxBlowupRank_dvd hNt A
        have hqs : s + 1 ≤ q := by nlinarith
        exact ⟨L.N * t, hNt, by rw [hq]; nlinarith⟩
  obtain ⟨t, ht, hmax⟩ := hstep h le_rfl
  obtain ⟨Z, hZ⟩ := exists_blowup_maxRank (t := t) A
  have hfull : (blowup A Z).rank = Fintype.card (Fin h × Fin t) := by
    apply le_antisymm (rank_le_card_height _)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hZ]
    exact hmax
  have hunit := mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr hfull)
  exact ⟨t, ht, Z, isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)⟩

end FullSubstitutionCore

end SecantCubic
