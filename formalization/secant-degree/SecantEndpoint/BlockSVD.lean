import SecantEndpoint.LimitPrinciple
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Compactness.Compact

noncomputable section
namespace SecantEndpoint
open Matrix Finset Module SecantDegree SecantThreshold Filter Topology
open scoped Classical ComplexOrder MatrixOrder

section CongruenceScaling
variable {n : ℕ} {E : Type} [Fintype E]

/-- A matrix `g : Matrix (Fin n) (Fin n) C` preserves the three-set partition `bank`. -/
def IsBlockDiag (bank : Fin n → Fin 3) (g : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j : Fin n, bank i ≠ bank j → g i j = 0

theorem isBlockDiag_one (bank : Fin n → Fin 3) :
    IsBlockDiag bank (1 : Matrix (Fin n) (Fin n) ℂ) := by
  intro i j hne
  have hij : i ≠ j := fun h => hne (congrArg bank h)
  simp [hij]

theorem isBlockDiag_mul {bank : Fin n → Fin 3} {g₁ g₂ : Matrix (Fin n) (Fin n) ℂ}
    (h₁ : IsBlockDiag bank g₁) (h₂ : IsBlockDiag bank g₂) :
    IsBlockDiag bank (g₁ * g₂) := by
  intro i j hne
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : bank i = bank k
  · rw [h₂ k j (by rwa [← hik]), mul_zero]
  · rw [h₁ i k hik, zero_mul]

theorem isBlockDiag_conjTranspose {bank : Fin n → Fin 3} {g : Matrix (Fin n) (Fin n) ℂ}
    (h : IsBlockDiag bank g) : IsBlockDiag bank gᴴ := by
  intro i j hne
  simp [conjTranspose_apply, h j i hne.symm]

theorem isBlockDiag_smul {bank : Fin n → Fin 3} (c : ℂ) {g : Matrix (Fin n) (Fin n) ℂ}
    (h : IsBlockDiag bank g) : IsBlockDiag bank (c • g) := by
  intro i j hne
  simp [h i j hne]

/-- Block-diagonal congruence preserves skewness and pair-support of every generator. -/
theorem congruence_pairSupported {bank : Fin n → Fin 3} {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsBlockDiag bank g) {A : Matrix (Fin n) (Fin n) ℂ} (hA : PairSupported bank A) :
    PairSupported bank (g * A * gᵀ) := by
  obtain ⟨b₁, b₂, hne, hsup⟩ := hA
  refine ⟨b₁, b₂, hne, fun i j hij => ?_⟩
  by_contra hnot
  apply hij
  simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  apply Finset.sum_eq_zero; intro k _
  apply Finset.sum_eq_zero; intro m _
  by_cases h1 : bank i = bank m
  · by_cases h2 : bank j = bank k
    · have hA0 : A m k = 0 := by
        by_contra hm
        apply hnot
        rw [h1, h2]
        exact hsup m k hm
      simp [hA0]
    · simp [hg j k h2]
  · simp [hg i m h1]

/-- For a tuple of pair-supported matrices, `D = sum S_e S_e^*` is block-diagonal. -/
theorem density_isBlockDiag {bank : Fin n → Fin 3} (S : E → Matrix (Fin n) (Fin n) ℂ)
    (hpair : ∀ e, PairSupported bank (S e)) :
    IsBlockDiag bank (density S) := by
  intro i j hne
  unfold density
  rw [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro e _
  obtain ⟨b₁, b₂, h12, hsup⟩ := hpair e
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h1 : S e i k = 0
  · rw [h1, zero_mul]
  · by_cases h2 : S e j k = 0
    · simp [conjTranspose_apply, h2]
    · exfalso
      rcases hsup i k h1 with ⟨hi, hk⟩ | ⟨hi, hk⟩ <;>
      rcases hsup j k h2 with ⟨hj, hk'⟩ | ⟨hj, hk'⟩
      · exact hne (hi.trans hj.symm)
      · exact h12 (hk'.symm.trans hk)
      · exact h12 (hk.symm.trans hk')
      · exact hne (hi.trans hj.symm)

private abbrev Fiber (bank : Fin n → Fin 3) (b : Fin 3) := {i : Fin n // bank i = b}

private def blockAt (bank : Fin n → Fin 3) (b : Fin 3) (g : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fiber bank b) (Fiber bank b) ℂ := g.submatrix Subtype.val Subtype.val

private lemma blockAt_one (bank : Fin n → Fin 3) (b : Fin 3) : blockAt bank b 1 = 1 :=
  Matrix.submatrix_one _ Subtype.val_injective

private lemma blockAt_mul {bank : Fin n → Fin 3} {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsBlockDiag bank g) (b : Fin 3) (h : Matrix (Fin n) (Fin n) ℂ) :
    blockAt bank b (g * h) = blockAt bank b g * blockAt bank b h := by
  ext i j
  simp only [blockAt, submatrix_apply, Matrix.mul_apply]
  let X := univ.filter (fun k : Fin n => bank k = b)
  calc
    _ = ∑ k ∈ X, g i.val k * h k j.val := by
      symm
      refine Finset.sum_subset (subset_univ X) fun k _ hk => ?_
      rw [hg _ k (fun e => hk (mem_filter.mpr ⟨mem_univ _, e.symm.trans i.property⟩)), zero_mul]
    _ = _ := Finset.sum_subtype (p := fun k => bank k = b) X (fun k => by simp [X])
      (fun k => g i.val k * h k j.val)

private lemma blockAt_ext {bank : Fin n → Fin 3} {g h : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsBlockDiag bank g) (hh : IsBlockDiag bank h)
    (he : ∀ b, blockAt bank b g = blockAt bank b h) : g = h := by
  ext i j
  by_cases hij : bank i = bank j
  · exact congrArg (fun M => M ⟨i, rfl⟩ ⟨j, hij.symm⟩) (he (bank i))
  · rw [hg i j hij, hh i j hij]

private def joinBlocks (bank : Fin n → Fin 3)
    (P : ∀ b, Matrix (Fiber bank b) (Fiber bank b) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if h : bank i = bank j then P (bank i) ⟨i, rfl⟩ ⟨j, h.symm⟩ else 0

private lemma joinBlocks_diag (bank : Fin n → Fin 3)
    (P : ∀ b, Matrix (Fiber bank b) (Fiber bank b) ℂ) : IsBlockDiag bank (joinBlocks bank P) :=
  fun i j h => by simp [joinBlocks, h]

private lemma blockAt_join (bank : Fin n → Fin 3)
    (P : ∀ b, Matrix (Fiber bank b) (Fiber bank b) ℂ) (b : Fin 3) :
    blockAt bank b (joinBlocks bank P) = P b := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  subst b
  simp only [blockAt, submatrix_apply, joinBlocks, Matrix.of_apply, dite_eq_left hj.symm]

private lemma joinBlocks_unitary (bank : Fin n → Fin 3)
    (P : ∀ b, Matrix (Fiber bank b) (Fiber bank b) ℂ) (hp : ∀ b, (P b)ᴴ * P b = 1) :
    (joinBlocks bank P)ᴴ * joinBlocks bank P = 1 := by
  have h := joinBlocks_diag bank P
  refine blockAt_ext (isBlockDiag_mul (isBlockDiag_conjTranspose h) h) (isBlockDiag_one _) fun b => ?_
  rw [blockAt_mul (isBlockDiag_conjTranspose h), blockAt_one]
  change (blockAt bank b (joinBlocks bank P))ᴴ * blockAt bank b (joinBlocks bank P) = 1
  rw [blockAt_join, hp]

private theorem positive_svd {I : Type} [Fintype I] [DecidableEq I] (g : Matrix I I ℂ)
    (hg : IsUnit g) : ∃ (U V : Matrix I I ℂ) (s : I → ℝ),
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ (∀ i, 0 < s i) ∧
      g = U * Matrix.diagonal (fun i => (s i : ℂ)) * V := by
  have hpd : (gᴴ * g).PosDef := by
    simpa only [Matrix.mul_one] using
      (Matrix.PosDef.one (n := I) (R := ℂ)).conjTranspose_mul_mul_same
        (mulVec_injective_iff_isUnit.mpr hg)
  let H := hpd.isHermitian
  let W : Matrix I I ℂ := H.eigenvectorUnitary
  have hW : W * Wᴴ = 1 := Unitary.coe_mul_star_self H.eigenvectorUnitary
  have hd : Wᴴ * (gᴴ * g) * W = Matrix.diagonal (RCLike.ofReal ∘ H.eigenvalues) :=
    by simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using
        H.conjStarAlgAut_star_eigenvectorUnitary
  let s (i : I) := Real.sqrt (H.eigenvalues i)
  have hs : ∀ i, 0 < s i := fun i => Real.sqrt_pos.mpr (hpd.eigenvalues_pos i)
  let D := Matrix.diagonal (fun i => (s i : ℂ))
  let D' := Matrix.diagonal (fun i => (s i : ℂ)⁻¹)
  have hD' : D'ᴴ = D' := by
    unfold D'
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  have hinv : D' * D = 1 := by
    unfold D' D
    rw [Matrix.diagonal_mul_diagonal]
    exact (congrArg Matrix.diagonal (funext fun i => inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr (hs i).ne'))).trans Matrix.diagonal_one
  have hD : D * D = Matrix.diagonal (RCLike.ofReal ∘ H.eigenvalues) := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    change (s i : ℂ) * (s i : ℂ) = (H.eigenvalues i : ℂ)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hpd.eigenvalues_pos i).le]
  refine ⟨g * W * D', Wᴴ, s, ?_, by rw [conjTranspose_conjTranspose, hW], hs, ?_⟩
  · calc
      _ = D' * (Wᴴ * (gᴴ * g) * W) * D' := by
        simp only [conjTranspose_mul, hD', Matrix.mul_assoc]
      _ = (D' * D) * (D * D') := by rw [hd, ← hD]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hinv, mul_eq_one_comm.mp hinv, one_mul]
  · symm
    calc
      _ = g * W * (D' * D) * Wᴴ := by simp only [D, Matrix.mul_assoc]
      _ = g := by rw [hinv, Matrix.mul_one, Matrix.mul_assoc, hW, Matrix.mul_one]
/-- Block SVD for an invertible block-diagonal matrix `g`: `g = U * diagonal s * V`
with `U, V` block-diagonal unitary and `s i > 0`. -/
theorem exists_block_svd {bank : Fin n → Fin 3} {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsBlockDiag bank g) (hunit : IsUnit g) :
    ∃ (U V : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → ℝ),
      IsBlockDiag bank U ∧ IsBlockDiag bank V ∧
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ (∀ i, 0 < s i) ∧
      g = U * Matrix.diagonal (fun i => (s i : ℂ)) * V := by
  have hb (b : Fin 3) : IsUnit (blockAt bank b g) := by
    have hr : blockAt bank b g * blockAt bank b g⁻¹ = 1 := by
      rw [← blockAt_mul hg, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
        blockAt_one]
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_of_mul_isUnit_left (y := (blockAt bank b g⁻¹).det)
      (by rw [← Matrix.det_mul, hr, Matrix.det_one]; exact isUnit_one)
  choose U V s hU hV hs hEq using fun b => positive_svd _ (hb b)
  let t (i : Fin n) : ℝ := s (bank i) ⟨i, rfl⟩
  let D := Matrix.diagonal (fun i => (t i : ℂ))
  have hd : IsBlockDiag bank D := by
    intro i j h
    exact Matrix.diagonal_apply_ne _ (fun hij => h (congrArg bank hij))
  have hdb (b) : blockAt bank b D = Matrix.diagonal (fun i => (s b i : ℂ)) := by
    unfold blockAt D
    rw [Matrix.submatrix_diagonal _ _ Subtype.val_injective]
    congr 1
    funext ⟨i, hi⟩
    subst b
    rfl
  have hu := joinBlocks_diag bank U
  have hv := joinBlocks_diag bank V
  refine ⟨_, _, t, hu, hv, joinBlocks_unitary bank U hU, joinBlocks_unitary bank V hV,
    fun i => hs _ _, blockAt_ext hg (isBlockDiag_mul (isBlockDiag_mul hu hd) hv) ?_⟩
  intro b
  rw [blockAt_mul (isBlockDiag_mul hu hd), blockAt_mul hu, blockAt_join, blockAt_join, hdb]
  exact hEq b

end CongruenceScaling
end SecantEndpoint
