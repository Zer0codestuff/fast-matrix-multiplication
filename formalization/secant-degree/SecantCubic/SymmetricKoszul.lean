import SecantCubic.Hodge

noncomputable section

namespace SecantCubic

open Finset Matrix MvPolynomial Filter
open scoped Kronecker

section SymmetricKoszul
open SecantThreshold.Koszul

/-- Symmetric Koszul slices `Q_i = [[0, C_i], [C_i^T, 0]]` of order `2 * M` (Section 10). -/
def symKoszulSlice (a : ℕ) (i : Fin (2 * a + 1)) :
    Matrix (Blade (2 * a + 1) a ⊕ Blade (2 * a + 1) (a + 1))
           (Blade (2 * a + 1) a ⊕ Blade (2 * a + 1) (a + 1)) ℂ :=
  fromBlocks 0 (contract a i) (create a i) 0

theorem symKoszulSlice_symmetric (a : ℕ) (i : Fin (2 * a + 1)) :
    (symKoszulSlice a i)ᵀ = symKoszulSlice a i := by
  unfold symKoszulSlice
  rw [fromBlocks_transpose, transpose_zero, contract_transpose_eq_create,
    create_transpose_eq_contract, transpose_zero]

/-- The Koszul map with symmetric slices `sum_i create a i ⊗ Q_i` is invertible of order `2*M^2`
for every `a >= 1` (Section 10). -/
def symKoszulBlock (a : ℕ) :
    Matrix (Blade (2 * a + 1) (a + 1) × (Blade (2 * a + 1) a ⊕ Blade (2 * a + 1) (a + 1)))
           (Blade (2 * a + 1) a × (Blade (2 * a + 1) a ⊕ Blade (2 * a + 1) (a + 1))) ℂ :=
  ∑ i : Fin (2 * a + 1), create a i ⊗ₖ symKoszulSlice a i

theorem symKoszulBlock_rank (a : ℕ) (ha : 1 ≤ a) :
    (symKoszulBlock a).rank = 2 * ((2 * a + 1).choose a) ^ 2 := by
  let L1 : Matrix (Blade (2 * a + 1) (a + 1) × Blade (2 * a + 1) a)
                  (Blade (2 * a + 1) a × Blade (2 * a + 1) (a + 1)) ℂ :=
    transfer (2 * a + 1) a a
  let L2 : Matrix (Blade (2 * a + 1) (a + 1) × Blade (2 * a + 1) (a + 1))
                  (Blade (2 * a + 1) a × Blade (2 * a + 1) a) ℂ :=
    ∑ i : Fin (2 * a + 1), create a i ⊗ₖ create a i
  obtain ⟨hr1, hbij1⟩ := square_full a ha
  let c : ℂ := (-1 : ℂ) ^ (∑ x : Fin (2 * a + 1), x.val)
  have hL2_eq : c • L2 =
      ((1 : Matrix (Blade (2 * a + 1) (a + 1)) (Blade (2 * a + 1) (a + 1)) ℂ) ⊗ₖ hodgeMat a) * L1 *
      ((1 : Matrix (Blade (2 * a + 1) a) (Blade (2 * a + 1) a) ℂ) ⊗ₖ hodgeMat a) := by
    unfold L1 L2 transfer
    rw [Matrix.mul_sum, Matrix.sum_mul, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      hodge_conjugate_contract, kronecker_smul]
  have hinj (E : Type) [Fintype E] [DecidableEq E] :
      Function.Injective ((1 : Matrix E E ℂ) ⊗ₖ hodgeMat a).mulVec := by
    intro x y he
    have h := congrArg (((1 : Matrix E E ℂ) ⊗ₖ (hodgeMat a)ᵀ).mulVec) he
    rw [mulVec_mulVec, mulVec_mulVec, ← mul_kronecker_mul, Matrix.one_mul,
      hodgeMat_transpose_mul, one_kronecker_one, one_mulVec, one_mulVec] at h
    exact h
  have hL2_inj : Function.Injective L2.mulVec := by
    intro x y hxy
    have h1 : (c • L2) *ᵥ x = (c • L2) *ᵥ y := by
      simp only [Matrix.smul_mulVec, hxy]
    rw [hL2_eq] at h1
    simp only [← mulVec_mulVec] at h1
    exact hinj _ (hbij1.1 (hinj _ h1))
  let eL : (Blade (2 * a + 1) (a + 1) × (Blade (2 * a + 1) a ⊕ Blade (2 * a + 1) (a + 1))) ≃
      (Blade (2 * a + 1) (a + 1) × Blade (2 * a + 1) a) ⊕
      (Blade (2 * a + 1) (a + 1) × Blade (2 * a + 1) (a + 1)) :=
    Equiv.prodSumDistrib _ _ _
  let eR : (Blade (2 * a + 1) a × (Blade (2 * a + 1) a ⊕ Blade (2 * a + 1) (a + 1))) ≃
      (Blade (2 * a + 1) a × Blade (2 * a + 1) a) ⊕
      (Blade (2 * a + 1) a × Blade (2 * a + 1) (a + 1)) :=
    Equiv.prodSumDistrib _ _ _
  have hblock : (symKoszulBlock a).submatrix eL.symm eR.symm = fromBlocks 0 L1 L2 0 := by
    ext r s
    cases r <;> cases s <;>
      simp [symKoszulBlock, symKoszulSlice, L1, L2, transfer, eL, eR,
        Matrix.sum_apply, kronecker_apply]
  have hsub_inj : Function.Injective (fromBlocks (0 : Matrix _ _ ℂ) L1 L2 0).mulVec := by
    intro x y hxy
    have h1 : L1 *ᵥ (x ∘ Sum.inr) = L1 *ᵥ (y ∘ Sum.inr) := by
      funext r
      have := congrFun hxy (Sum.inl r)
      simpa [fromBlocks_mulVec] using this
    have h2 : L2 *ᵥ (x ∘ Sum.inl) = L2 *ᵥ (y ∘ Sum.inl) := by
      funext r
      have := congrFun hxy (Sum.inr r)
      simpa [fromBlocks_mulVec] using this
    have hr := hbij1.1 h1
    have hl := hL2_inj h2
    funext i
    cases i with
    | inl i => exact congrFun hl i
    | inr i => exact congrFun hr i
  have hcard_eq : Fintype.card (Blade (2 * a + 1) a ×
      (Blade (2 * a + 1) a ⊕ Blade (2 * a + 1) (a + 1))) = 2 * ((2 * a + 1).choose a) ^ 2 := by
    have hsym : (2 * a + 1).choose (a + 1) = (2 * a + 1).choose a := by
      rw [show a + 1 = (2 * a + 1) - a by omega]
      exact Nat.choose_symm (by omega)
    simp only [Fintype.card_prod, Fintype.card_sum, blade_card, hsym]
    ring
  have hrank : ((symKoszulBlock a).submatrix eL.symm eR.symm).rank =
      2 * ((2 * a + 1).choose a) ^ 2 := by
    rw [hblock]
    have hli := mulVec_injective_iff.mp hsub_inj
    have hr := hli.rank_matrix
    rw [rank_transpose] at hr
    rw [hr, ← Fintype.card_congr eR, hcard_eq]
  rw [rank_submatrix] at hrank
  exact hrank

end SymmetricKoszul

end SecantCubic
