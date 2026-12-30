import SecantQuant.ExteriorPower

noncomputable section
namespace SecantQuant
open Finset Matrix
open scoped Classical ComplexOrder

/-- Single basis blade `e_i` (degree 1). -/
def extBasis {N : ℕ} (i : Fin N) : ExtAlg N :=
  fun C => if C = {i} then 1 else 0

/-- Exterior 2-form `Omega_S = sum_{i < j} S i j • e_i ∧ e_j` of a matrix `S`. -/
def twoForm {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) : ExtAlg N :=
  fun C => ∑ i : Fin N, ∑ j : Fin N, if i < j ∧ C = {i, j} then S i j else 0

lemma twoForm_empty {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) : twoForm S ∅ = 0 := by
  unfold twoForm
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have : (∅ : Finset (Fin N)) ≠ {i, j} := (Finset.insert_nonempty i {j}).ne_empty.symm
  simp [this]

lemma twoForm_isEven {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) : IsEvenExt (twoForm S) := by
  intro A hodd
  unfold twoForm
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · exfalso
    rcases h with ⟨hlt, rfl⟩
    have hcard : ({i, j} : Finset (Fin N)).card = 2 := Finset.card_pair hlt.ne
    rw [hcard] at hodd
    exact Nat.not_even_iff_odd.mpr hodd even_two
  · rfl

lemma twoForm_add {N : ℕ} (S₁ S₂ : Matrix (Fin N) (Fin N) ℂ) :
    twoForm (S₁ + S₂) = twoForm S₁ + twoForm S₂ := by
  funext C
  simp only [twoForm, Pi.add_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

lemma twoForm_smul {N : ℕ} (c : ℂ) (S : Matrix (Fin N) (Fin N) ℂ) :
    twoForm (c • S) = c • twoForm S := by
  funext C
  simp only [twoForm, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

lemma twoForm_neg {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) :
    twoForm (-S) = (-1 : ℂ) • twoForm S := by
  rw [← neg_one_smul ℂ S, twoForm_smul]

/-- Pfaffian of principal submatrix `S[A, A]`, defined as the `A`-coordinate of `exp_∧(twoForm S)`. -/
def pfaffian {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (A : Finset (Fin N)) : ℂ :=
  extExp (twoForm S) A

lemma extPow_twoForm_card {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) :
    ∀ (k : ℕ) (A : Finset (Fin N)), A.card ≠ 2 * k → extPow (twoForm S) k A = 0
  | 0, A, hne => by
    simp only [mul_zero, Finset.card_ne_zero] at hne
    simp [extPow, extOne, hne]
  | k + 1, A, hne => by
    rw [extPow]
    unfold wedge
    refine Finset.sum_eq_zero fun B hB => ?_
    by_cases hcardB : B.card = 2 * k
    · have hsub := Finset.mem_powerset.mp hB
      have hsum := Finset.card_sdiff_add_card_eq_card hsub
      have hdiff_ne : (A \ B).card ≠ 2 := by omega
      have hzero : twoForm S (A \ B) = 0 := by
        unfold twoForm
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        split_ifs with h
        · exfalso
          rcases h with ⟨hlt, heq⟩
          rw [heq, Finset.card_pair hlt.ne] at hdiff_ne
          exact hdiff_ne rfl
        · rfl
      rw [hzero, mul_zero]
    · rw [extPow_twoForm_card S k B hcardB, mul_zero, zero_mul]

lemma pfaffian_odd {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) {A : Finset (Fin N)}
    (hodd : Odd A.card) : pfaffian S A = 0 := by
  unfold pfaffian extExp
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hne : A.card ≠ 2 * k := by
    intro h
    rw [h] at hodd
    exact Nat.not_even_iff_odd.mpr hodd ⟨k, by ring⟩
  rw [extPow_twoForm_card S k A hne, mul_zero]

lemma pfaffian_empty {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) : pfaffian S ∅ = 1 := by
  unfold pfaffian extExp
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single 0]
  · simp [extPow, extOne]
  · intro k _ hk0
    have hne : (∅ : Finset (Fin N)).card ≠ 2 * k := by simp; omega
    rw [extPow_twoForm_card S k ∅ hne, mul_zero]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos N))).elim

lemma pfaffian_neg {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (A : Finset (Fin N)) :
    pfaffian (-S) A = (-1 : ℂ) ^ (A.card / 2) * pfaffian S A := by
  unfold pfaffian extExp
  simp only [twoForm_neg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  have hpow_smul : ∀ (k : ℕ) (c : ℂ) (x : ExtAlg N), extPow (c • x) k = (c ^ k) • extPow x k := by
    intro k c x
    induction k with
    | zero => simp [extPow]
    | succ k ih => rw [extPow, ih, wedge_smul_left, wedge_smul_right, smul_smul, pow_succ, extPow]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hcard : A.card = 2 * k
  · rw [hpow_smul, Pi.smul_apply, smul_eq_mul, hcard, Nat.mul_div_cancel_left k (by decide)]
    ring
  · rw [hpow_smul, Pi.smul_apply, smul_eq_mul, extPow_twoForm_card S k A hcard]
    ring

lemma pfaffian_conj {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (A : Finset (Fin N)) :
    pfaffian (S.map star) A = star (pfaffian S A) := by
  have hsgn_star : ∀ (X Y : Finset (Fin N)), star (shuffleSign X Y) = shuffleSign X Y := by
    intro X Y; unfold shuffleSign; simp
  have hwedge_star : ∀ (x y : ExtAlg N) (C : Finset (Fin N)),
      wedge (fun B => star (x B)) (fun B => star (y B)) C = star (wedge x y C) := by
    intro x y C
    unfold wedge
    rw [star_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [star_mul', star_mul', hsgn_star]
  have hpow_star : ∀ (x : ExtAlg N) (k : ℕ) (C : Finset (Fin N)),
      extPow (fun B => star (x B)) k C = star (extPow x k C) := by
    intro x k
    induction k with
    | zero => intro C; simp only [extPow, extOne]; split_ifs <;> simp
    | succ k ih =>
      intro C
      rw [extPow, extPow]
      have h1 : extPow (fun B => star (x B)) k = fun B => star (extPow x k B) := funext ih
      rw [h1, hwedge_star]
  have htwo : twoForm (S.map star) = fun B => star (twoForm S B) := by
    funext B
    unfold twoForm
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  unfold pfaffian extExp
  simp only [htwo, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hpow_star, star_mul', star_inv₀, star_natCast]

/-- Helper: `pfaffian S A` depends only on entries `S i j` for `i, j ∈ A` (`i < j`). -/
lemma pfaffian_congr_on {N : ℕ} {S₁ S₂ : Matrix (Fin N) (Fin N) ℂ} {A : Finset (Fin N)}
    (h : ∀ i ∈ A, ∀ j ∈ A, i < j → S₁ i j = S₂ i j) :
    pfaffian S₁ A = pfaffian S₂ A := by
  have hpow : ∀ (k : ℕ) (C : Finset (Fin N)), C ⊆ A →
      extPow (twoForm S₁) k C = extPow (twoForm S₂) k C := by
    intro k
    induction k with
    | zero => intro C _; rfl
    | succ k ih =>
      intro C hCA
      rw [extPow, extPow]
      unfold wedge
      refine Finset.sum_congr rfl fun B hB => ?_
      have hBC := Finset.mem_powerset.mp hB
      rw [ih B (hBC.trans hCA)]
      congr 1
      unfold twoForm
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · rcases hij with ⟨hlt, heq⟩
        have hsub : C \ B ⊆ A := Finset.sdiff_subset.trans hCA
        rw [heq] at hsub
        have hi : i ∈ A := hsub (mem_insert_self _ _)
        have hj : j ∈ A := hsub (by simp)
        exact h i hi j hj hlt
      · rfl
  unfold pfaffian extExp
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => by rw [hpow k A Finset.Subset.rfl]

end SecantQuant
