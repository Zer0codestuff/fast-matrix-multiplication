import SecantCubic.PencilRank
import SecantCubic.Envelope
import SecantThreshold.SkewRank

noncomputable section

namespace SecantCubic

open Matrix Finset Module SecantThreshold
open scoped Classical ComplexOrder MatrixOrder

section WeightedPrefixInequality

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]

omit [DecidableEq I] in
/-- Sharp prefix constant: for a skew pencil of rank `2b` (`b ≥ 1`), every row subset of rank `r`
satisfies `compRank (restrictRows S s) ≤ r / blockCost b`. -/
private theorem compRank_le_div_blockCost {J : Type} [Fintype J] {r b : ℕ} (hb : 1 ≤ b) (hr : r ≤ 2 * b)
    (T : E → Matrix I J ℂ) (hTr : maxRank T = r) :
    (compRank T : ℝ) ≤ (r : ℝ) / blockCost b := by
  by_cases hr0 : r = 0
  · subst hr0
    rw [(maxRank_eq_zero_iff T).mp hTr, compRank_zero]
    simp
  · have hpos := blockCost_pos hb
    rw [le_div_iff₀ hpos]
    by_cases hb1 : b = 1
    · subst hb1
      rw [blockCost_one]
      have hu := compRank_le_two_mul_sub_one r T hTr (by omega)
      rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl
      · have hu1 : (compRank T : ℝ) ≤ 1 := by exact_mod_cast hu
        push_cast
        linarith
      · have hu3 : (compRank T : ℝ) ≤ 3 := by exact_mod_cast hu
        push_cast
        linarith
    · have hb2 : 2 ≤ b := by omega
      rw [blockCost_of_ge_two hb2]
      by_cases hr3 : r < 3
      · have hu := compRank_le_two_mul_sub_one r T hTr (by omega)
        have hden : (0 : ℝ) < (2 * (b : ℝ) - 1) := by
          have : (2 : ℝ) ≤ b := Nat.cast_le.mpr hb2; linarith
        rw [← mul_div_assoc, div_le_iff₀ hden]
        have hr2 : r = 1 ∨ r = 2 := by omega
        rcases hr2 with rfl | rfl
        · have hu1 : (compRank T : ℝ) ≤ 1 := by exact_mod_cast hu
          have hbR : (2 : ℝ) ≤ b := Nat.cast_le.mpr hb2
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right hu1 (Nat.cast_nonneg (α := ℝ) b)]
        · have hu3 : (compRank T : ℝ) ≤ 3 := by exact_mod_cast hu
          have hbR : (2 : ℝ) ≤ b := Nat.cast_le.mpr hb2
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right hu3 (Nat.cast_nonneg (α := ℝ) b)]
      · have hu := compRank_le_two_mul_sub_two r T hTr (by omega)
        have hden : (0 : ℝ) < (2 * (b : ℝ) - 1) := by
          have : (2 : ℝ) ≤ b := Nat.cast_le.mpr hb2; linarith
        rw [← mul_div_assoc, div_le_iff₀ hden]
        have huR : (compRank T : ℝ) ≤ 2 * (r : ℝ) - 2 := by
          have hcast : ((2 * r - 2 : ℕ) : ℝ) = 2 * (r : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega)]; push_cast; rfl
          rw [← hcast]; exact Nat.cast_le.mpr hu
        have hrR : (r : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hr
        have hbR : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
        nlinarith

/-- Equation (16): sharp weighted row-prefix inequality for any skew pencil `S` with
`density S ≤ m I`, yielding an invertible principal submatrix on `J` of even size `2b` with
`∑_{j ∈ J} w_j ≥ (blockCost b / m) ∑_i w_i (D_L)_{ii}`. -/
theorem weighted_prefix_ineq (S : E → Matrix I I ℂ) (m : ℝ) (hm : 0 < m)
    (hs : ∀ e, (S e)ᵀ = -S e) (hd : density S ≤ (m : ℂ) • (1 : Matrix I I ℂ))
    (hpos : 0 < maxRank S) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ (z : E → ℂ) (J : Finset I) (b : ℕ),
      1 ≤ b ∧ J.card = 2 * b ∧ (principal (pencil S z) J).det ≠ 0 ∧
      (blockCost b / m) * (∑ i, w i * ((density S) i i).re) ≤ ∑ j ∈ J, w j := by
  obtain ⟨z, hz⟩ := generic_pencil S
  have hskew : (pencil S z)ᵀ = -pencil S z := by
    simp [pencil, transpose_sum, hs, sum_neg_distrib]
  -- Since `z` maximizes `restrictRows (pencil S y) univ`, `(pencil S z).rank = maxRank S`!
  have hrz_eq : (pencil S z).rank = maxRank S := by
    apply le_antisymm (pencil_rank_le_maxRank S z)
    obtain ⟨z', hz'⟩ := exists_pencil_maxRank S
    rw [← hz']
    have huniv : ∀ M : Matrix I I ℂ, (restrictRows M univ).rank = M.rank := fun M => by
      rw [row_rank, rowSpace, coe_univ, Set.image_univ, ← finrank_span_range_row]
    rw [← huniv (pencil S z'), ← huniv (pencil S z)]
    exact hz univ z'
  -- Also `(pencil S z).rank` is even (from `principal_invertible` on a greedy row basis)!
  obtain ⟨J₀, _, he₀, hc₀, _, _⟩ := greedy_rows (pencil S z) (fun _ => 0) 0
    (fun _ => by simp) univ (fun _ => 0) (fun _ _ => le_rfl)
  obtain ⟨_, heven₀⟩ := principal_invertible (pencil S z) hskew J₀ he₀ hc₀
  have hrank_even : Even (pencil S z).rank := by
    have hfr : finrank ℂ (rowSpace (pencil S z) univ) = (pencil S z).rank := by
      rw [← row_rank, row_rank, rowSpace, coe_univ, Set.image_univ, ← finrank_span_range_row]
    rwa [← hfr, ← hc₀]
  obtain ⟨b, hb_eq⟩ := hrank_even
  have hb_two : (pencil S z).rank = 2 * b := by omega
  have hb_pos : 1 ≤ b := by omega
  -- Prove the sharp prefix bound for EVERY `s : Finset I` with constant `M = m / blockCost b`!
  have hpref : ∀ s : Finset I,
      ∑ i ∈ s, ((density S) i i).re ≤ (m / blockCost b) * ((restrictRows (pencil S z) s).rank : ℝ) := by
    intro s
    let T (e : E) : Matrix s I ℂ := restrictRows (S e) s
    have hT_hl : ∑ e, T e * (T e)ᴴ ≤ (m : ℂ) • (1 : Matrix s s ℂ) := by
      have hleft : ∑ e, T e * (T e)ᴴ =
          (density S).submatrix (fun i : s => i.val) (fun i : s => i.val) := by
        ext i j; simp [density, T, restrictRows, Matrix.sum_apply, Matrix.mul_apply]
      rw [hleft, Matrix.le_iff]
      have hsub := (Matrix.le_iff.mp hd).submatrix (fun i : s => i.val)
      have hone : ((m : ℂ) • (1 : Matrix I I ℂ)).submatrix (fun i : s => i.val)
          (fun i : s => i.val) = (m : ℂ) • (1 : Matrix s s ℂ) := by
        ext i j; simp [Matrix.one_apply]
      rwa [← hone]
    have hT_hr : ∑ e, (T e)ᴴ * T e ≤ (m : ℂ) • (1 : Matrix I I ℂ) := by
      have hres : ∀ e, (T e)ᴴ * T e ≤ (S e)ᴴ * S e := fun e => by
        have eq : (S e)ᴴ * S e - (T e)ᴴ * T e =
            (restrictRows (S e) sᶜ)ᴴ * restrictRows (S e) sᶜ := by
          ext i j
          rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
            sub_eq_iff_eq_add, add_comm, ← sum_add_sum_compl s (fun k => (S e)ᴴ i k * S e k j)]
          simp only [T, restrictRows, conjTranspose_apply, submatrix_apply, id_eq]
          rw [← sum_attach s, ← sum_attach sᶜ]; rfl
        rw [Matrix.le_iff, eq]
        exact posSemidef_conjTranspose_mul_self _
      exact (sum_le_sum fun e _ => hres e).trans (skew_dual_cap S m hs hd)
    have hfrob := frobenius_compRank_bound T m hT_hl hT_hr
    have htr_eq : (∑ e, T e * (T e)ᴴ).trace.re = ∑ i ∈ s, ((density S) i i).re := by
      have hleft : ∑ e, T e * (T e)ᴴ =
          (density S).submatrix (fun i : s => i.val) (fun i : s => i.val) := by
        ext i j; simp [density, T, restrictRows, Matrix.sum_apply, Matrix.mul_apply]
      rw [hleft, Matrix.trace, Complex.re_sum, ← sum_attach s]
      rfl
    rw [htr_eq] at hfrob
    have hT_maxRk : maxRank T = (restrictRows (pencil S z) s).rank := by
      apply le_antisymm
      · obtain ⟨y, hy⟩ := exists_pencil_maxRank T
        rw [← hy]
        have hpen : pencil T y = restrictRows (pencil S y) s := by
          ext i j; simp [T, restrictRows, pencil, Matrix.sum_apply]
        rw [hpen]
        exact hz s y
      · have hpen : restrictRows (pencil S z) s = pencil T z := by
          ext i j; simp [T, restrictRows, pencil, Matrix.sum_apply]
        rw [hpen]
        exact pencil_rank_le_maxRank T z
    have hT_le2b : maxRank T ≤ 2 * b := by
      rw [hT_maxRk, ← hb_two]
      exact (rank_submatrix_le_of_finite_height _ _ _)
    have hcomp_le := compRank_le_div_blockCost hb_pos hT_le2b T rfl
    rw [hT_maxRk] at hcomp_le
    calc ∑ i ∈ s, ((density S) i i).re
        ≤ m * (compRank T : ℝ) := hfrob
      _ ≤ m * (((restrictRows (pencil S z) s).rank : ℝ) / blockCost b) :=
          mul_le_mul_of_nonneg_left hcomp_le hm.le
      _ = (m / blockCost b) * ((restrictRows (pencil S z) s).rank : ℝ) := by ring
  obtain ⟨J, _, he, hc, _, hsum⟩ :=
    greedy_rows (pencil S z) (fun i => ((density S) i i).re) (m / blockCost b)
      hpref univ w (fun i _ => hw i)
  obtain ⟨hdet, _⟩ := principal_invertible (pencil S z) hskew J he hc
  have hJcard : J.card = 2 * b := by
    have hfr : finrank ℂ (rowSpace (pencil S z) univ) = (pencil S z).rank := by
      rw [← row_rank, row_rank, rowSpace, coe_univ, Set.image_univ, ← finrank_span_range_row]
    rw [hc, hfr, hb_two]
  have hpos_cost := blockCost_pos hb_pos
  have hineq : (blockCost b / m) * (∑ i, w i * ((density S) i i).re) ≤ ∑ j ∈ J, w j := by
    have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg hpos_cost.le hm.le)
    have hcancel : (blockCost b / m) * (m / blockCost b) = 1 := by
      field_simp [hm.ne', hpos_cost.ne']
    linarith [show (blockCost b / m) * ((m / blockCost b) * ∑ j ∈ J, w j) = ∑ j ∈ J, w j by
      rw [← mul_assoc, hcancel, one_mul]]
  exact ⟨z, J, b, hb_pos, hJcard, hdet, hineq⟩

end WeightedPrefixInequality

end SecantCubic
