import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace Sp07

/-- Helper: left edge weight q_{i-1} (or 0 at i = 0). -/
def qLeft {N : ℕ} (q : Fin (N - 1) → ℝ) (i : Fin N) : ℝ :=
  if h : 0 < i.1 then q ⟨i.1 - 1, by omega⟩ else 0

/-- Helper: right edge weight q_i (or 0 at i = N - 1). -/
def qRight {N : ℕ} (q : Fin (N - 1) → ℝ) (i : Fin N) : ℝ :=
  if h : i.1 + 1 < N then q ⟨i.1, by omega⟩ else 0

/-- Tridiagonal quadratic form z^T L z = ∑ q_i (z_{i+1} - z_i)^2 + ∑ p_i z_i^2. -/
def tridiagForm {N : ℕ} (p : Fin N → ℝ) (q : Fin (N - 1) → ℝ) (z : Fin N → ℝ) : ℝ :=
  (∑ i : Fin (N - 1), q i * (z ⟨i.1 + 1, by omega⟩ - z ⟨i.1, by omega⟩) ^ 2) +
  ∑ i : Fin N, p i * (z i) ^ 2

private lemma sum_dite_pos {N : ℕ} (f : Fin (N - 1) → ℝ) :
    (∑ i : Fin N, if h : 0 < i.1 then f ⟨i.1 - 1, by omega⟩ else 0) =
      ∑ j : Fin (N - 1), f j := by
  cases N with
  | zero => simp
  | succ M =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add,
      Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel]
    rfl

private lemma sum_dite_lt {N : ℕ} (f : Fin (N - 1) → ℝ) :
    (∑ i : Fin N, if h : i.1 + 1 < N then f ⟨i.1, by omega⟩ else 0) =
      ∑ j : Fin (N - 1), f j := by
  cases N with
  | zero => simp
  | succ M =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
    apply Finset.sum_congr rfl
    intro j _
    have hj : j.1 + 1 < M + 1 := Nat.succ_lt_succ j.2
    simp [hj]

/-- Key telescoping identity: for ANY nonzero pivots d : Fin N → ℝ,
    expanding ∑ d_i (z_i - (q_i/d_i) z_{i+1})^2 matches tridiagForm up to diagonal remainders. -/
theorem tridiag_ldl_identity {N : ℕ} (hN : 1 ≤ N)
    (p d : Fin N → ℝ) (q : Fin (N - 1) → ℝ) (hd : ∀ i, d i ≠ 0) (z : Fin N → ℝ) :
    let y : Fin N → ℝ := fun i =>
      if h : i.1 + 1 < N then z i - (q ⟨i.1, by omega⟩ / d i) * z ⟨i.1 + 1, by omega⟩ else z i
    let rem : Fin N → ℝ := fun i =>
      p i + qLeft q i + qRight q i - d i -
        if h : 0 < i.1 then (q ⟨i.1 - 1, by omega⟩) ^ 2 / d ⟨i.1 - 1, by omega⟩ else 0
    tridiagForm p q z = (∑ i : Fin N, d i * (y i) ^ 2) + ∑ i : Fin N, rem i * (z i) ^ 2 := by
  intro y rem
  have h1 : ∀ i : Fin N,
      d i * (y i) ^ 2 =
        d i * (z i) ^ 2 +
        (if h : i.1 + 1 < N then
          -2 * q ⟨i.1, by omega⟩ * z i * z ⟨i.1 + 1, by omega⟩ +
          ((q ⟨i.1, by omega⟩) ^ 2 / d i) * (z ⟨i.1 + 1, by omega⟩) ^ 2
        else 0) := by
    intro i
    by_cases h : i.1 + 1 < N
    · simp only [y, h, ↓reduceDIte]
      have hdi : d i ≠ 0 := hd i
      field_simp [hdi]
      ring
    · simp only [y, h, ↓reduceDIte, add_zero]
  have hsum_d :
      ∑ i : Fin N, d i * (y i) ^ 2 =
        (∑ i : Fin N, d i * (z i) ^ 2) +
        (∑ j : Fin (N - 1),
          (-2 * q j * z ⟨j.1, by omega⟩ * z ⟨j.1 + 1, by omega⟩ +
           ((q j) ^ 2 / d ⟨j.1, by omega⟩) * (z ⟨j.1 + 1, by omega⟩) ^ 2)) := by
    simp_rw [h1]
    rw [Finset.sum_add_distrib]
    congr 1
    exact sum_dite_lt (fun j : Fin (N - 1) =>
      -2 * q j * z ⟨j.1, by omega⟩ * z ⟨j.1 + 1, by omega⟩ +
      ((q j) ^ 2 / d ⟨j.1, by omega⟩) * (z ⟨j.1 + 1, by omega⟩) ^ 2)
  have hqL : ∑ i : Fin N, qLeft q i * (z i) ^ 2 =
      ∑ j : Fin (N - 1), q j * (z ⟨j.1 + 1, by omega⟩) ^ 2 := by
    have : ∀ i : Fin N, qLeft q i * (z i) ^ 2 =
        if h : 0 < i.1 then q ⟨i.1 - 1, by omega⟩ * (z ⟨(i.1 - 1) + 1, by omega⟩) ^ 2 else 0 := by
      intro i; by_cases h : 0 < i.1
      · simp only [qLeft, h, ↓reduceDIte]
        have heq : (⟨i.1 - 1 + 1, by omega⟩ : Fin N) = i := by ext; simp; omega
        rw [heq]
      · simp [qLeft, h]
    simp_rw [this]
    exact sum_dite_pos (fun j : Fin (N - 1) => q j * (z ⟨j.1 + 1, by omega⟩) ^ 2)
  have hqR : ∑ i : Fin N, qRight q i * (z i) ^ 2 =
      ∑ j : Fin (N - 1), q j * (z ⟨j.1, by omega⟩) ^ 2 := by
    have : ∀ i : Fin N, qRight q i * (z i) ^ 2 =
        if h : i.1 + 1 < N then q ⟨i.1, by omega⟩ * (z ⟨i.1, by omega⟩) ^ 2 else 0 := by
      intro i; by_cases h : i.1 + 1 < N <;> simp [qRight, h]
    simp_rw [this]
    exact sum_dite_lt (fun j : Fin (N - 1) => q j * (z ⟨j.1, by omega⟩) ^ 2)
  have hqD : ∑ i : Fin N,
      (if h : 0 < i.1 then (q ⟨i.1 - 1, by omega⟩) ^ 2 / d ⟨i.1 - 1, by omega⟩ else 0) * (z i) ^ 2 =
      ∑ j : Fin (N - 1), ((q j) ^ 2 / d ⟨j.1, by omega⟩) * (z ⟨j.1 + 1, by omega⟩) ^ 2 := by
    have : ∀ i : Fin N,
        (if h : 0 < i.1 then (q ⟨i.1 - 1, by omega⟩) ^ 2 / d ⟨i.1 - 1, by omega⟩ else 0) * (z i) ^ 2 =
        if h : 0 < i.1 then
          ((q ⟨i.1 - 1, by omega⟩) ^ 2 / d ⟨i.1 - 1, by omega⟩) * (z ⟨(i.1 - 1) + 1, by omega⟩) ^ 2
        else 0 := by
      intro i; by_cases h : 0 < i.1
      · simp only [h, ↓reduceDIte]
        have heq : (⟨i.1 - 1 + 1, by omega⟩ : Fin N) = i := by ext; simp; omega
        rw [heq]
      · simp [h]
    simp_rw [this]
    exact sum_dite_pos (fun j : Fin (N - 1) =>
      ((q j) ^ 2 / d ⟨j.1, by omega⟩) * (z ⟨j.1 + 1, by omega⟩) ^ 2)
  have hrem : ∑ i : Fin N, rem i * (z i) ^ 2 =
      (∑ i : Fin N, p i * (z i) ^ 2) +
      (∑ j : Fin (N - 1), q j * (z ⟨j.1 + 1, by omega⟩) ^ 2) +
      (∑ j : Fin (N - 1), q j * (z ⟨j.1, by omega⟩) ^ 2) -
      (∑ i : Fin N, d i * (z i) ^ 2) -
      (∑ j : Fin (N - 1), ((q j) ^ 2 / d ⟨j.1, by omega⟩) * (z ⟨j.1 + 1, by omega⟩) ^ 2) := by
    simp only [rem, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hqL, hqR, hqD]
  rw [hsum_d, hrem, tridiagForm]
  have hpair :
      (∑ j : Fin (N - 1), q j * (z ⟨j.1 + 1, by omega⟩ - z ⟨j.1, by omega⟩) ^ 2) =
      (∑ j : Fin (N - 1), -2 * q j * z ⟨j.1, by omega⟩ * z ⟨j.1 + 1, by omega⟩) +
      (∑ j : Fin (N - 1), q j * (z ⟨j.1 + 1, by omega⟩) ^ 2) +
      (∑ j : Fin (N - 1), q j * (z ⟨j.1, by omega⟩) ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1; ext j; ring
  rw [Finset.sum_add_distrib]
  linarith

/-- Abel summation relating κ' = L̃ g to y = L̃^T z: ∑ κ'_i z_i = ∑ g_i y_i. -/
theorem abel_sum_ldl {N : ℕ} (d g : Fin N → ℝ) (q : Fin (N - 1) → ℝ) (z : Fin N → ℝ) :
    let y : Fin N → ℝ := fun i =>
      if h : i.1 + 1 < N then z i - (q ⟨i.1, by omega⟩ / d i) * z ⟨i.1 + 1, by omega⟩ else z i
    let κ' : Fin N → ℝ := fun i =>
      g i - if h : 0 < i.1 then (q ⟨i.1 - 1, by omega⟩ / d ⟨i.1 - 1, by omega⟩) * g ⟨i.1 - 1, by omega⟩ else 0
    ∑ i : Fin N, κ' i * z i = ∑ i : Fin N, g i * y i := by
  intro y κ'
  have hL : ∑ i : Fin N, κ' i * z i =
      (∑ i : Fin N, g i * z i) -
      ∑ j : Fin (N - 1), (q j / d ⟨j.1, by omega⟩) * g ⟨j.1, by omega⟩ * z ⟨j.1 + 1, by omega⟩ := by
    have h1 : ∀ i : Fin N, κ' i * z i = g i * z i -
        if h : 0 < i.1 then
          (q ⟨i.1 - 1, by omega⟩ / d ⟨i.1 - 1, by omega⟩) * g ⟨i.1 - 1, by omega⟩ *
            z ⟨(i.1 - 1) + 1, by omega⟩
        else 0 := by
      intro i; by_cases h : 0 < i.1
      · simp only [κ', h, ↓reduceDIte]
        have heq : (⟨i.1 - 1 + 1, by omega⟩ : Fin N) = i := by ext; simp; omega
        rw [heq]; ring
      · simp [κ', h]
    simp_rw [h1, Finset.sum_sub_distrib]
    congr 1
    exact sum_dite_pos (fun j : Fin (N - 1) =>
      (q j / d ⟨j.1, by omega⟩) * g ⟨j.1, by omega⟩ * z ⟨j.1 + 1, by omega⟩)
  have hR : ∑ i : Fin N, g i * y i =
      (∑ i : Fin N, g i * z i) -
      ∑ j : Fin (N - 1), (q j / d ⟨j.1, by omega⟩) * g ⟨j.1, by omega⟩ * z ⟨j.1 + 1, by omega⟩ := by
    have h1 : ∀ i : Fin N, g i * y i = g i * z i -
        if h : i.1 + 1 < N then
          (q ⟨i.1, by omega⟩ / d ⟨i.1, by omega⟩) * g ⟨i.1, by omega⟩ * z ⟨i.1 + 1, by omega⟩
        else 0 := by
      intro i; by_cases h : i.1 + 1 < N
      · simp only [y, h, ↓reduceDIte]; ring
      · simp [y, h]
    simp_rw [h1, Finset.sum_sub_distrib]
    congr 1
    exact sum_dite_lt (fun j : Fin (N - 1) =>
      (q j / d ⟨j.1, by omega⟩) * g ⟨j.1, by omega⟩ * z ⟨j.1 + 1, by omega⟩)
  rw [hL, hR]

/-- Lemma A (Angular PSD): positive witness a_i certifying tridiagForm (p + A) q z ≥ 0. -/
theorem angular_psd_of_witness {N : ℕ} (hN : 1 ≤ N)
    (p A a : Fin N → ℝ) (q : Fin (N - 1) → ℝ)
    (ha_pos : ∀ i, 0 < a i)
    (ha_dom : ∀ i : Fin N,
      a i + (if h : 0 < i.1 then (q ⟨i.1 - 1, by omega⟩) ^ 2 / a ⟨i.1 - 1, by omega⟩ else 0) ≤
        p i + A i + qLeft q i + qRight q i)
    (z : Fin N → ℝ) :
    0 ≤ tridiagForm (fun i => p i + A i) q z := by
  rw [tridiag_ldl_identity hN (fun i => p i + A i) a q (fun i => (ha_pos i).ne') z]
  apply add_nonneg
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (ha_pos i).le (sq_nonneg _)
  · refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (sq_nonneg _)
    have := ha_dom i
    linarith

/-- Lemma B (Radial + Rank-1 PSD): witness (b, g) with one negative pivot b_m < 0
    and 1/R + ∑ g_i^2 / b_i ≤ 0 certifying tridiagForm p q z + R * (∑ κ'_i z_i)^2 ≥ 0. -/
theorem radial_rank1_psd_of_witness {N : ℕ} (hN : 1 ≤ N)
    (p b g : Fin N → ℝ) (q : Fin (N - 1) → ℝ) (R : ℝ) (m : Fin N)
    (hR : 0 < R)
    (hb_pos : ∀ i : Fin N, i ≠ m → 0 < b i)
    (hb_neg : b m < 0)
    (hb_dom : ∀ i : Fin N,
      b i + (if h : 0 < i.1 then (q ⟨i.1 - 1, by omega⟩) ^ 2 / b ⟨i.1 - 1, by omega⟩ else 0) ≤
        p i + qLeft q i + qRight q i)
    (hschur : 1 / R + ∑ i : Fin N, (g i) ^ 2 / b i ≤ 0)
    (z : Fin N → ℝ) :
    let κ' : Fin N → ℝ := fun i =>
      g i - if h : 0 < i.1 then (q ⟨i.1 - 1, by omega⟩ / b ⟨i.1 - 1, by omega⟩) * g ⟨i.1 - 1, by omega⟩ else 0
    0 ≤ tridiagForm p q z + R * (∑ i : Fin N, κ' i * z i) ^ 2 := by
  intro κ'
  have hb_ne : ∀ i, b i ≠ 0 := fun i => by
    by_cases h : i = m
    · subst h; exact hb_neg.ne
    · exact (hb_pos i h).ne'
  let y : Fin N → ℝ := fun i =>
    if h : i.1 + 1 < N then z i - (q ⟨i.1, by omega⟩ / b i) * z ⟨i.1 + 1, by omega⟩ else z i
  have hL : ∑ i : Fin N, b i * (y i) ^ 2 ≤ tridiagForm p q z := by
    rw [tridiag_ldl_identity hN p b q hb_ne z]
    have hrem : 0 ≤ ∑ i : Fin N,
        (p i + qLeft q i + qRight q i - b i -
          if h : 0 < i.1 then (q ⟨i.1 - 1, by omega⟩) ^ 2 / b ⟨i.1 - 1, by omega⟩ else 0) * (z i) ^ 2 := by
      refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (sq_nonneg _)
      linarith [hb_dom i]
    linarith
  have hκ : ∑ i : Fin N, κ' i * z i = ∑ i : Fin N, g i * y i := abel_sum_ldl b g q z
  suffices hsuff : 0 ≤ (∑ i : Fin N, b i * (y i) ^ 2) + R * (∑ i : Fin N, g i * y i) ^ 2 by
    rw [hκ]; linarith
  let S : Finset (Fin N) := Finset.univ.erase m
  have hm_mem : m ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ m
  have hsum_by : ∑ i : Fin N, b i * (y i) ^ 2 = b m * (y m) ^ 2 + ∑ i ∈ S, b i * (y i) ^ 2 :=
    (Finset.add_sum_erase _ _ hm_mem).symm
  have hsum_gy : ∑ i : Fin N, g i * y i = g m * y m + ∑ i ∈ S, g i * y i :=
    (Finset.add_sum_erase _ _ hm_mem).symm
  have hsum_schur : ∑ i : Fin N, (g i) ^ 2 / b i = (g m) ^ 2 / b m + ∑ i ∈ S, (g i) ^ 2 / b i :=
    (Finset.add_sum_erase _ _ hm_mem).symm
  rw [hsum_by, hsum_gy]
  rw [hsum_schur] at hschur
  set Sp : ℝ := ∑ i ∈ S, (g i) ^ 2 / b i
  set Yp : ℝ := ∑ i ∈ S, b i * (y i) ^ 2
  set Bsum : ℝ := ∑ i ∈ S, g i * y i
  have hSp_nonneg : 0 ≤ Sp := Finset.sum_nonneg fun i hi =>
    div_nonneg (sq_nonneg _) (hb_pos i (Finset.ne_of_mem_erase hi)).le
  have hYp_nonneg : 0 ≤ Yp := Finset.sum_nonneg fun i hi =>
    mul_nonneg (hb_pos i (Finset.ne_of_mem_erase hi)).le (sq_nonneg _)
  have hCS : Bsum ^ 2 ≤ Sp * Yp := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun i => g i / Real.sqrt (b i)) (fun i => Real.sqrt (b i) * y i)
    have h1 : ∑ i ∈ S, (g i / Real.sqrt (b i)) * (Real.sqrt (b i) * y i) = Bsum := by
      apply Finset.sum_congr rfl; intro i hi
      have hbi : 0 < b i := hb_pos i (Finset.ne_of_mem_erase hi)
      have hsq : Real.sqrt (b i) ≠ 0 := (Real.sqrt_pos.mpr hbi).ne'
      field_simp [hsq]
    have h2 : ∑ i ∈ S, (g i / Real.sqrt (b i)) ^ 2 = Sp := by
      apply Finset.sum_congr rfl; intro i hi
      have hbi : 0 < b i := hb_pos i (Finset.ne_of_mem_erase hi)
      rw [div_pow, Real.sq_sqrt hbi.le]
    have h3 : ∑ i ∈ S, (Real.sqrt (b i) * y i) ^ 2 = Yp := by
      apply Finset.sum_congr rfl; intro i hi
      have hbi : 0 < b i := hb_pos i (Finset.ne_of_mem_erase hi)
      rw [mul_pow, Real.sq_sqrt hbi.le]
    rw [h1, h2, h3] at h
    exact h
  set bm := -b m
  have hbm_pos : 0 < bm := by linarith
  have hcond : (1 + R * Sp) * bm ≤ R * (g m) ^ 2 := by
    have h1 : 1 / R + Sp ≤ (g m) ^ 2 / bm := by
      have : (g m) ^ 2 / b m = -((g m) ^ 2 / bm) := by simp [bm, div_neg]
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_pos hR hbm_pos).le
    have hRne : R ≠ 0 := hR.ne'
    have hbmne : bm ≠ 0 := hbm_pos.ne'
    have hL' : (1 / R + Sp) * (R * bm) = (1 + R * Sp) * bm := by field_simp [hRne]
    have hR' : ((g m) ^ 2 / bm) * (R * bm) = R * (g m) ^ 2 := by field_simp [hbmne]
    linarith
  have hpos_fac : 0 < 1 + R * Sp := by nlinarith
  by_cases hSp0 : Sp = 0
  · have hB0 : Bsum = 0 := by
      have : Bsum ^ 2 ≤ 0 := by simpa [hSp0] using hCS
      nlinarith
    rw [hB0, add_zero]
    have : bm * (y m) ^ 2 ≤ R * (g m) ^ 2 * (y m) ^ 2 := by
      have h1 : bm ≤ R * (g m) ^ 2 := by simpa [hSp0] using hcond
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have : -bm * (y m) ^ 2 + Yp + R * (g m * y m) ^ 2 ≥ 0 := by
      nlinarith [hYp_nonneg]
    linarith
  · have hSp_pos : 0 < Sp := lt_of_le_of_ne hSp_nonneg (Ne.symm hSp0)
    have hpoly :
        (1 + R * Sp) * (Bsum ^ 2 - Sp * bm * (y m) ^ 2 + R * Sp * (g m * y m + Bsum) ^ 2) =
        ((1 + R * Sp) * Bsum + R * Sp * g m * y m) ^ 2 +
        Sp * (R * (g m) ^ 2 - (1 + R * Sp) * bm) * (y m) ^ 2 := by ring
    have hquad_nonneg : 0 ≤ Bsum ^ 2 - Sp * bm * (y m) ^ 2 + R * Sp * (g m * y m + Bsum) ^ 2 := by
      have hrhs : 0 ≤ ((1 + R * Sp) * Bsum + R * Sp * g m * y m) ^ 2 +
          Sp * (R * (g m) ^ 2 - (1 + R * Sp) * bm) * (y m) ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hSp_pos.le (by linarith)) (sq_nonneg _))
      nlinarith
    have hscaled : 0 ≤ Sp * (-bm * (y m) ^ 2 + Yp + R * (g m * y m + Bsum) ^ 2) := by
      have : Sp * (-bm * (y m) ^ 2 + Yp + R * (g m * y m + Bsum) ^ 2) =
          (Sp * Yp - Bsum ^ 2) + (Bsum ^ 2 - Sp * bm * (y m) ^ 2 + R * Sp * (g m * y m + Bsum) ^ 2) := by ring
      linarith
    have hfinal : 0 ≤ -bm * (y m) ^ 2 + Yp + R * (g m * y m + Bsum) ^ 2 := by nlinarith
    linarith

end Sp07
