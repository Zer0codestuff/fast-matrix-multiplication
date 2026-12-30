import Mathlib.LinearAlgebra.Matrix.Rank


noncomputable section

namespace SecantCubic

open Finset Matrix MvPolynomial
open scoped Kronecker Classical

section GaussianOverDivisionRing

variable {D : Type*} [DivisionRing D]

private def swapMat (m : ℕ) (a b : Fin m) : Matrix (Fin m) (Fin m) D :=
  Matrix.of fun i j => if i = Equiv.swap a b j then 1 else 0

private theorem swapMat_mul_self (m : ℕ) (a b : Fin m) :
    swapMat (D := D) m a b * swapMat m a b = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Equiv.swap a b i)]
  · simp [swapMat]
  · intro k _ hk
    have : i ≠ Equiv.swap a b k := fun h => hk (by rw [h, Equiv.swap_apply_self])
    simp [swapMat, this]
  · intro hm; exact (hm (mem_univ _)).elim

private theorem isUnit_of_mul_eq_one_both {R : Type*} [Monoid R] (a b : R)
    (hab : a * b = 1) (hba : b * a = 1) : IsUnit a :=
  ⟨⟨a, b, hab, hba⟩, rfl⟩

private theorem swapMat_isUnit (m : ℕ) (a b : Fin m) : IsUnit (swapMat (D := D) m a b) :=
  isUnit_of_mul_eq_one_both _ _ (swapMat_mul_self m a b) (swapMat_mul_self m a b)

private def scaleRowMat (m : ℕ) (a : Fin m) (c : D) : Matrix (Fin m) (Fin m) D :=
  Matrix.diagonal fun i => if i = a then c else 1

private theorem scaleRowMat_isUnit (m : ℕ) (a : Fin m) {c : D} (hc : c ≠ 0) :
    IsUnit (scaleRowMat m a c) := by
  refine isUnit_of_mul_eq_one_both _ (scaleRowMat m a c⁻¹) ?_ ?_
  · ext i j
    simp only [scaleRowMat, diagonal_mul_diagonal, diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hia : i = a <;> simp [hia, mul_inv_cancel₀ hc]
    · simp [hij]
  · ext i j
    simp only [scaleRowMat, diagonal_mul_diagonal, diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hia : i = a <;> simp [hia, inv_mul_cancel₀ hc]
    · simp [hij]

private def elimRowMat (m : ℕ) (hm : 0 < m) (v : Fin m → D) (_hv0 : v ⟨0, hm⟩ = 0) :
    Matrix (Fin m) (Fin m) D :=
  Matrix.of fun i j => (if i = j then 1 else 0) + if j = ⟨0, hm⟩ then v i else 0

private theorem elimRowMat_mul_neg {m : ℕ} (hm : 0 < m) (v : Fin m → D) (hv0 : v ⟨0, hm⟩ = 0) :
    elimRowMat m hm v hv0 * elimRowMat m hm (-v) (by simp [hv0]) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k : Fin m,
      elimRowMat m hm v hv0 i k * elimRowMat m hm (-v) (by simp [hv0]) k j =
      (if i = k then elimRowMat m hm (-v) (by simp [hv0]) k j else 0) +
      (if k = ⟨0, hm⟩ then v i * elimRowMat m hm (-v) (by simp [hv0]) k j else 0) := by
    intro k
    simp only [elimRowMat, of_apply, add_mul, ite_mul, one_mul, zero_mul]
  simp_rw [hterm, sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', mem_univ, ite_true]
  by_cases hj : j = ⟨0, hm⟩
  · subst hj
    by_cases hi : i = ⟨0, hm⟩
    · subst hi; simp [elimRowMat, hv0]
    · simp [elimRowMat, hi, hv0]
  · by_cases hij : i = j
    · subst hij; simp [elimRowMat, Ne.symm hj, hj]
    · simp [elimRowMat, Ne.symm hj, hj, hij]

private theorem elimRowMat_isUnit {m : ℕ} (hm : 0 < m) (v : Fin m → D) (hv0 : v ⟨0, hm⟩ = 0) :
    IsUnit (elimRowMat m hm v hv0) := by
  have h1 := elimRowMat_mul_neg hm v hv0
  have h2 := elimRowMat_mul_neg hm (-v) (by simp [hv0])
  have hneg : elimRowMat m hm (-(-v)) (by simp [hv0]) = elimRowMat m hm v hv0 := by
    ext i j; simp [elimRowMat]
  rw [hneg] at h2
  exact isUnit_of_mul_eq_one_both _ _ h1 h2

private def elimColMat (n : ℕ) (hn : 0 < n) (w : Fin n → D) (_hw0 : w ⟨0, hn⟩ = 0) :
    Matrix (Fin n) (Fin n) D :=
  Matrix.of fun i j => (if i = j then 1 else 0) + if i = ⟨0, hn⟩ then w j else 0

private theorem elimColMat_mul_neg {n : ℕ} (hn : 0 < n) (w : Fin n → D) (hw0 : w ⟨0, hn⟩ = 0) :
    elimColMat n hn w hw0 * elimColMat n hn (-w) (by simp [hw0]) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k : Fin n,
      elimColMat n hn w hw0 i k * elimColMat n hn (-w) (by simp [hw0]) k j =
      (if i = k then elimColMat n hn (-w) (by simp [hw0]) k j else 0) +
      (if i = ⟨0, hn⟩ then w k * elimColMat n hn (-w) (by simp [hw0]) k j else 0) := by
    intro k
    simp only [elimColMat, of_apply, add_mul, ite_mul, one_mul, zero_mul]
  simp_rw [hterm, sum_add_distrib, Finset.sum_ite_eq, mem_univ, ite_true]
  by_cases hi : i = ⟨0, hn⟩
  · subst hi
    have hsum : (∑ k : Fin n, w k * elimColMat n hn (-w) (by simp [hw0]) k j) = w j := by
      have hsub : ∀ k : Fin n, w k * elimColMat n hn (-w) (by simp [hw0]) k j =
          (if k = j then w k else 0) + (if k = ⟨0, hn⟩ then w k * (-w j) else 0) := by
        intro k
        simp only [elimColMat, of_apply, Pi.neg_apply, mul_add, mul_ite, mul_one, mul_zero]
      simp_rw [hsub, sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true, hw0, zero_mul, add_zero]
    simp only [ite_true, hsum]
    simp only [elimColMat, of_apply, Pi.neg_apply]
    by_cases hj : ⟨0, hn⟩ = j
    · subst hj; simp [hw0]
    · simp [hj]
  · simp [elimColMat, hi]

private theorem elimColMat_isUnit {n : ℕ} (hn : 0 < n) (w : Fin n → D) (hw0 : w ⟨0, hn⟩ = 0) :
    IsUnit (elimColMat n hn w hw0) := by
  have h1 := elimColMat_mul_neg hn w hw0
  have h2 := elimColMat_mul_neg hn (-w) (by simp [hw0])
  have hneg : elimColMat n hn (-(-w)) (by simp [hw0]) = elimColMat n hn w hw0 := by
    ext i j; simp [elimColMat]
  rw [hneg] at h2
  exact isUnit_of_mul_eq_one_both _ _ h1 h2

private def liftBlock (m : ℕ) (P : Matrix (Fin m) (Fin m) D) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) D :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => P i' j') j) i

private theorem liftBlock_mul (m : ℕ) (P Q : Matrix (Fin m) (Fin m) D) :
    liftBlock m P * liftBlock m Q = liftBlock m (P * Q) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [liftBlock]
  · simp [liftBlock]
  · simp [liftBlock]
  · simp [liftBlock, Matrix.mul_apply]

private theorem liftBlock_one (m : ℕ) : liftBlock m (1 : Matrix (Fin m) (Fin m) D) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [liftBlock, Matrix.one_apply]
  · simp [liftBlock, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero _)]
  · simp [liftBlock, Matrix.one_apply]
  · simp [liftBlock, Matrix.one_apply, Fin.succ_inj]

private theorem liftBlock_isUnit (m : ℕ) {P : Matrix (Fin m) (Fin m) D} (hP : IsUnit P) :
    IsUnit (liftBlock m P) := by
  obtain ⟨u, rfl⟩ := hP
  exact isUnit_of_mul_eq_one_both _ (liftBlock m ↑(u⁻¹))
    (by rw [liftBlock_mul, Units.mul_inv, liftBlock_one])
    (by rw [liftBlock_mul, Units.inv_mul, liftBlock_one])

/-- Gaussian elimination over any division ring `D`:
every `m x n` matrix over `D` is two-sided equivalent (`P * M * Q`) to a diagonal `0/1` matrix
with `s <= min m n` ones on the leading diagonal. -/
theorem divisionRing_gaussian_elim :
    ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) D),
      ∃ (s : ℕ) (P : Matrix (Fin m) (Fin m) D) (Q : Matrix (Fin n) (Fin n) D),
        s ≤ m ∧ s ≤ n ∧ IsUnit P ∧ IsUnit Q ∧
        P * M * Q = Matrix.of fun i j => if i.val = j.val ∧ i.val < s then 1 else 0 := by
  intro m
  induction m with
  | zero =>
    intro n M
    refine ⟨0, 1, 1, le_rfl, Nat.zero_le n, isUnit_one, isUnit_one, ?_⟩
    ext i j; exact Fin.elim0 i
  | succ m ih =>
    intro n M
    by_cases hM : M = 0
    · subst hM
      refine ⟨0, 1, 1, Nat.zero_le _, Nat.zero_le _, isUnit_one, isUnit_one, ?_⟩
      ext i j; simp
    · have hex : ∃ i j, M i j ≠ 0 := by
        by_contra hall; push Not at hall
        apply hM; ext i j; exact hall i j
      obtain ⟨i₀, j₀, hne⟩ := hex
      have hn : 0 < n := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 j₀
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      let P₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) D :=
        scaleRowMat (m + 1) 0 (M i₀ j₀)⁻¹ * swapMat (m + 1) 0 i₀
      let Q₁ : Matrix (Fin (n' + 1)) (Fin (n' + 1)) D := swapMat (n' + 1) 0 j₀
      have hP₁ : IsUnit P₁ := (scaleRowMat_isUnit _ _ (inv_ne_zero hne)).mul (swapMat_isUnit _ _ _)
      have hQ₁ : IsUnit Q₁ := swapMat_isUnit _ _ _
      let M₁ := P₁ * M * Q₁
      have hM₁_00 : M₁ 0 0 = 1 := by
        have hswapL : ∀ i j, (swapMat (D := D) (m + 1) 0 i₀ * M) i j = M (Equiv.swap 0 i₀ i) j := by
          intro i j
          rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap 0 i₀ i)]
          · simp [swapMat]
          · intro k _ hk
            have : i ≠ Equiv.swap 0 i₀ k := fun h => hk (by rw [h, Equiv.swap_apply_self])
            simp [swapMat, this]
          · intro hm; exact (hm (mem_univ _)).elim
        have hswapR : ∀ (A : Matrix (Fin (m + 1)) (Fin (n' + 1)) D) i j,
            (A * swapMat (D := D) (n' + 1) 0 j₀) i j = A i (Equiv.swap 0 j₀ j) := by
          intro A i j
          rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap 0 j₀ j)]
          · simp [swapMat]
          · intro k _ hk
            simp [swapMat, hk]
          · intro hm; exact (hm (mem_univ _)).elim
        dsimp only [M₁, P₁, Q₁]
        rw [hswapR, Matrix.mul_assoc]
        simp only [scaleRowMat, diagonal_mul, ite_true, hswapL, Equiv.swap_apply_left,
          inv_mul_cancel₀ hne]
      let v : Fin (m + 1) → D := fun i => if i = 0 then 0 else -M₁ i 0
      have hv0 : v 0 = 0 := by simp [v]
      let P₂ := elimRowMat (m + 1) (Nat.succ_pos m) v hv0
      have hP₂ : IsUnit P₂ := elimRowMat_isUnit (Nat.succ_pos m) v hv0
      let M₂ := P₂ * M₁
      have hM₂_col0 : ∀ i : Fin (m + 1), M₂ i 0 = if i = 0 then 1 else 0 := by
        intro i
        dsimp only [M₂, P₂]
        rw [Matrix.mul_apply]
        have hterm : ∀ k : Fin (m + 1),
            elimRowMat (m + 1) (Nat.succ_pos m) v hv0 i k * M₁ k 0 =
            (if i = k then M₁ k 0 else 0) + (if k = 0 then v i * M₁ k 0 else 0) := by
          intro k
          simp only [elimRowMat, of_apply, add_mul, ite_mul, one_mul, zero_mul]
          rfl
        simp_rw [hterm, sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', mem_univ, ite_true,
          hM₁_00, mul_one]
        by_cases hi : i = 0
        · subst hi; simp [v, hM₁_00]
        · simp [v, hi]
      let w : Fin (n' + 1) → D := fun j => if j = 0 then 0 else -M₂ 0 j
      have hw0 : w 0 = 0 := by simp [w]
      let Q₂ := elimColMat (n' + 1) (Nat.succ_pos n') w hw0
      have hQ₂ : IsUnit Q₂ := elimColMat_isUnit (Nat.succ_pos n') w hw0
      let M₃ := M₂ * Q₂
      have hM₃_00 : M₃ 0 0 = 1 := by
        dsimp only [M₃, Q₂]
        rw [Matrix.mul_apply]
        have hterm : ∀ k : Fin (n' + 1),
            M₂ 0 k * elimColMat (n' + 1) (Nat.succ_pos n') w hw0 k 0 =
            (if k = 0 then M₂ 0 k else 0) + (if k = 0 then M₂ 0 k * w 0 else 0) := by
          intro k; simp only [elimColMat, of_apply, mul_add, mul_ite, mul_one, mul_zero]; rfl
        simp_rw [hterm, sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true, hw0, mul_zero,
          add_zero, hM₂_col0 0, ite_true]
      have hM₃_col0 : ∀ i : Fin m, M₃ i.succ 0 = 0 := by
        intro i
        dsimp only [M₃, Q₂]
        rw [Matrix.mul_apply]
        have hterm : ∀ k : Fin (n' + 1),
            M₂ i.succ k * elimColMat (n' + 1) (Nat.succ_pos n') w hw0 k 0 =
            (if k = 0 then M₂ i.succ k else 0) + (if k = 0 then M₂ i.succ k * w 0 else 0) := by
          intro k; simp only [elimColMat, of_apply, mul_add, mul_ite, mul_one, mul_zero]; rfl
        simp_rw [hterm, sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true, hw0, mul_zero,
          add_zero, hM₂_col0 i.succ, ite_eq_right (Fin.succ_ne_zero i)]
      have hM₃_row0 : ∀ j : Fin n', M₃ 0 j.succ = 0 := by
        intro j
        dsimp only [M₃, Q₂]
        rw [Matrix.mul_apply]
        have hterm : ∀ k : Fin (n' + 1),
            M₂ 0 k * elimColMat (n' + 1) (Nat.succ_pos n') w hw0 k j.succ =
            (if k = j.succ then M₂ 0 k else 0) + (if k = 0 then M₂ 0 k * w j.succ else 0) := by
          intro k; simp only [elimColMat, of_apply, mul_add, mul_ite, mul_one, mul_zero]; rfl
        simp_rw [hterm, sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true,
          hM₂_col0 0, ite_true, one_mul]
        simp [w, Fin.succ_ne_zero j]
      let M' : Matrix (Fin m) (Fin n') D := Matrix.of fun i j => M₃ i.succ j.succ
      obtain ⟨s', P', Q', hs'm, hs'n, hP', hQ', hM'⟩ := ih n' M'
      refine ⟨s' + 1, liftBlock m P' * (P₂ * P₁), (Q₁ * Q₂) * liftBlock n' Q',
        Nat.succ_le_succ hs'm, Nat.succ_le_succ hs'n,
        (liftBlock_isUnit m hP').mul (hP₂.mul hP₁),
        (hQ₁.mul hQ₂).mul (liftBlock_isUnit n' hQ'), ?_⟩
      have hassoc : (liftBlock m P' * (P₂ * P₁)) * M * ((Q₁ * Q₂) * liftBlock n' Q') =
          liftBlock m P' * M₃ * liftBlock n' Q' := by
        simp only [M₃, M₂, M₁, Matrix.mul_assoc]
      rw [hassoc]
      have hblock_M₃ : M₃ = Matrix.of fun i j =>
          Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => M' i' j') j) i := by
        ext i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · exact hM₃_00
        · exact hM₃_row0 j'
        · exact hM₃_col0 i'
        · rfl
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp_rw [Matrix.mul_apply, Fin.sum_univ_succ, hblock_M₃]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [liftBlock]
      · simp [liftBlock]
      · simp [liftBlock]
      · have hsub : (∑ k : Fin n', (∑ l : Fin m, P' i' l * M' l k) * Q' k j') =
            (P' * M' * Q') i' j' := by
          simp only [Matrix.mul_apply]
        simp only [liftBlock, of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_mul,
          zero_add, sum_const_zero, Fin.val_succ, Nat.succ_inj, Nat.succ_lt_succ_iff]
        rw [hsub, hM']
        rfl

end GaussianOverDivisionRing

end SecantCubic
