import SecantCubic.DivisionAlgebra

noncomputable section

namespace SecantCubic

open Finset Matrix Module MvPolynomial
open scoped Kronecker Classical

section SymmetricDoublingAndDirectSum

/-- Symmetric doubling of square matrices `Z_j`: `T_j = [[0, Z_j], [Z_j^T, 0]]` (Section 9). -/
def symDouble {t : ℕ} (Z : Matrix (Fin t) (Fin t) ℂ) :
    Matrix (Fin t ⊕ Fin t) (Fin t ⊕ Fin t) ℂ :=
  fromBlocks 0 Z Zᵀ 0

theorem symDouble_transpose {t : ℕ} (Z : Matrix (Fin t) (Fin t) ℂ) :
    (symDouble Z)ᵀ = symDouble Z := by
  unfold symDouble
  rw [fromBlocks_transpose, transpose_zero, transpose_transpose]

/-- If `S_j` are skew-symmetric and `T_j` are symmetric, then `∑ S_j ⊗ T_j` is skew-symmetric. -/
theorem blowup_skew_of_sym {n l : ℕ} {I : Type*} [Fintype I]
    (S : Fin l → Matrix (Fin n) (Fin n) ℂ) (T : Fin l → Matrix I I ℂ)
    (hS : ∀ j, (S j)ᵀ = -S j) (hT : ∀ j, (T j)ᵀ = T j) :
    (∑ j : Fin l, S j ⊗ₖ T j)ᵀ = -(∑ j : Fin l, S j ⊗ₖ T j) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [transpose_apply, Matrix.sum_apply, kronecker_apply, Matrix.neg_apply,
    ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M j₁ i₁) (hS j)
  have h2 := congrArg (fun M : Matrix I I ℂ => M j₂ i₂) (hT j)
  simp only [transpose_apply, Matrix.neg_apply] at h1 h2
  rw [h1, h2]; ring

/-- Symmetric doubling rank bound (Section 9):
If `S_j` are skew-symmetric `n x n` matrices whose `h x h` submatrix `A_j` satisfies
`det(∑ A_j ⊗ Z_j) ≠ 0`, then `∑ S_j ⊗ symDouble(Z_j)` is skew-symmetric of rank `>= 2 * h * t`! -/
theorem symmetric_doubling_rank {n h l t : ℕ}
    (S : Fin l → Matrix (Fin n) (Fin n) ℂ) (hS : ∀ j, (S j)ᵀ = -S j)
    (rIdx cIdx : Fin h → Fin n)
    (Z : Fin l → Matrix (Fin t) (Fin t) ℂ)
    (hdet : (blowup (fun j => (S j).submatrix rIdx cIdx) Z).det ≠ 0) :
    2 * h * t ≤ (∑ j : Fin l, S j ⊗ₖ symDouble (Z j)).rank := by
  -- Select opposite physical halves for the two copies of the minor.
  let B := blowup (fun j => (S j).submatrix rIdx cIdx) Z
  let rMap : (Fin h × Fin t) ⊕ (Fin h × Fin t) → Fin n × (Fin t ⊕ Fin t) :=
    Sum.elim (fun p => (rIdx p.1, Sum.inl p.2)) (fun p => (cIdx p.1, Sum.inr p.2))
  let cMap : (Fin h × Fin t) ⊕ (Fin h × Fin t) → Fin n × (Fin t ⊕ Fin t) :=
    Sum.elim (fun p => (rIdx p.1, Sum.inl p.2)) (fun p => (cIdx p.1, Sum.inr p.2))
  -- Check the 4 blocks on `(rMap, cMap)`:
  -- (inl p, inl q): `symDouble (Z j) (inl p.2) (inl q.2) = 0`
  -- (inl p, inr q): `S j (rIdx p.1) (cIdx q.1) * Z j p.2 q.2` = `B p q`!
  -- (inr p, inl q): `S j (cIdx p.1) (rIdx q.1) * (Z j)ᵀ p.2 q.2 = -S j (rIdx q.1) (cIdx p.1) * Z j q.2 p.2 = -B q p = (-Bᵀ) p q`!
  -- (inr p, inr q): `0`!
  have hsub : (∑ j : Fin l, S j ⊗ₖ symDouble (Z j)).submatrix rMap cMap =
      fromBlocks 0 B (-Bᵀ) 0 := by
    ext x y
    rcases x with ⟨i, a⟩ | ⟨i, a⟩ <;> rcases y with ⟨k, b⟩ | ⟨k, b⟩
    · simp [rMap, cMap, Matrix.sum_apply, symDouble]
    · simp [rMap, cMap, B, blowup, Matrix.sum_apply, symDouble]
    · simp only [submatrix_apply, rMap, cMap, Sum.elim_inr, Sum.elim_inl, Matrix.sum_apply,
        kronecker_apply, symDouble, fromBlocks_apply₂₁, Matrix.neg_apply, transpose_apply,
        B, blowup, ← Finset.sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      have hskew := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M (rIdx k) (cIdx i)) (hS j)
      simp only [transpose_apply, Matrix.neg_apply] at hskew
      rw [hskew]; ring
    · simp [rMap, cMap, Matrix.sum_apply, symDouble]
  have hdet_full : (fromBlocks (0 : Matrix _ _ ℂ) B (-Bᵀ) 0).det ≠ 0 := by
    have hB_inj := mulVec_injective_iff_isUnit.mpr
      ((B.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr hdet))
    have hBt_det : (-Bᵀ).det ≠ 0 := by
      rw [det_neg, det_transpose]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hdet
    have hBt_inj := mulVec_injective_iff_isUnit.mpr
      (((-Bᵀ).isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr hBt_det))
    have hfull_inj : Function.Injective (fromBlocks (0 : Matrix _ _ ℂ) B (-Bᵀ) 0).mulVec := by
      intro x y hxy
      have h1 : B *ᵥ (x ∘ Sum.inr) = B *ᵥ (y ∘ Sum.inr) := by
        funext p; simpa [fromBlocks_mulVec] using congrFun hxy (Sum.inl p)
      have h2 : (-Bᵀ) *ᵥ (x ∘ Sum.inl) = (-Bᵀ) *ᵥ (y ∘ Sum.inl) := by
        funext p; simpa [fromBlocks_mulVec] using congrFun hxy (Sum.inr p)
      have hr := hB_inj h1
      have hl := hBt_inj h2
      funext p; cases p with
      | inl p => exact congrFun hl p
      | inr p => exact congrFun hr p
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (mulVec_injective_iff_isUnit.mp hfull_inj))
  have hrk := rank_of_det_ne_zero hdet_full
  rw [← hsub, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hrk
  have hle : ((∑ j : Fin l, S j ⊗ₖ symDouble (Z j)).submatrix rMap cMap).rank ≤
      (∑ j : Fin l, S j ⊗ₖ symDouble (Z j)).rank :=
    rank_submatrix_le_of_finite_width _ _ _
  rw [mul_assoc, two_mul, ← hrk]
  exact hle

/-- Direct-sum construction on physical size `D = (2 * t) * m` (Section 9):
Taking `m` disjoint symmetric copies `T_j^{(m)} = symDouble(Z_j) ⊗ I_m` yields a skew-symmetric
matrix `∑ S_j ⊗ T_j^{(m)}` of rank at least `h * (2 * t * m)`! -/
theorem direct_sum_skew_rank {n h l t : ℕ} (m : ℕ)
    (S : Fin l → Matrix (Fin n) (Fin n) ℂ) (hS : ∀ j, (S j)ᵀ = -S j)
    (rIdx cIdx : Fin h → Fin n)
    (Z : Fin l → Matrix (Fin t) (Fin t) ℂ)
    (hdet : (blowup (fun j => (S j).submatrix rIdx cIdx) Z).det ≠ 0) :
    h * (2 * t * m) ≤
      (∑ j : Fin l, S j ⊗ₖ (symDouble (Z j) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).rank := by
  let M₀ := ∑ j : Fin l, S j ⊗ₖ symDouble (Z j)
  have hM₀_rk : 2 * h * t ≤ M₀.rank := symmetric_doubling_rank S hS rIdx cIdx Z hdet
  obtain ⟨r0, c0, hdet0⟩ := SecantThreshold.rank_minor M₀
  let eAssoc : (Fin n × ((Fin t ⊕ Fin t) × Fin m)) ≃ ((Fin n × (Fin t ⊕ Fin t)) × Fin m) :=
    (Equiv.prodAssoc _ _ _).symm
  have hbig : (∑ j : Fin l, S j ⊗ₖ (symDouble (Z j) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).submatrix
      eAssoc.symm eAssoc.symm = M₀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext ⟨⟨i, a⟩, u⟩ ⟨⟨k, b⟩, v⟩
    simp [M₀, eAssoc, Matrix.sum_apply, Finset.sum_mul, mul_assoc]
  let rows : Fin M₀.rank × Fin m → (Fin n × (Fin t ⊕ Fin t)) × Fin m := fun ⟨p, u⟩ => (r0 p, u)
  let cols : Fin M₀.rank × Fin m → (Fin n × (Fin t ⊕ Fin t)) × Fin m := fun ⟨p, u⟩ => (c0 p, u)
  have hsub_eq : (M₀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)).submatrix rows cols =
      (M₀.submatrix r0 c0) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext ⟨p, u⟩ ⟨q, v⟩; simp [rows, cols]
  have hdet_sub : ((M₀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)).submatrix rows cols).det ≠ 0 := by
    rw [hsub_eq, det_kronecker, det_one, one_pow, mul_one]
    exact pow_ne_zero _ hdet0
  have hrk := rank_of_det_ne_zero hdet_sub
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hrk
  have hle1 : ((M₀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)).submatrix rows cols).rank ≤
      (M₀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)).rank :=
    rank_submatrix_le_of_finite_width _ _ _
  have hbig_rank := congrArg Matrix.rank hbig
  rw [rank_submatrix] at hbig_rank
  have hle2 : h * (2 * t * m) ≤ M₀.rank * m := by
    have : h * (2 * t * m) = (2 * h * t) * m := by ring
    rw [this]
    exact Nat.mul_le_mul_right m hM₀_rk
  exact hle2.trans (hrk.symm.le.trans (hle1.trans hbig_rank.symm.le))

end SymmetricDoublingAndDirectSum

end SecantCubic
