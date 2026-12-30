import SecantEndpoint.CompressionRank
import SecantThreshold.SkewRank
import Mathlib.Topology.Order.IntermediateValue

/-!
# Smoothed-maximum potential and prefix rank ratios

Unconditional Lean 4 proofs of Section 4 of
`three-factor-secant-endpoint-and-compression-rank`:
- Simplex threshold `t(x, sigma)` solving `sum (x_i - t)_+ = sigma`, existence,
  uniqueness, and bounds `max x_i - sigma <= t <= max x_i`.
- Simplex projection weights `w_i = (x_i - t)_+ / sigma`, completing-the-square
  strong concavity, uniqueness of maximizer, and `(1 / sigma)`-Lipschitz continuity.
- Smoothed-maximum potential `Phi(n, p, sigma)`: coordinatewise monotonicity,
  sandwich bounds `max n_i <= Phi(n, p, sigma) <= max n_i + sigma * p / 2`,
  and tail-drop lower bound.
- Abel summation and prefix rank ratio for skew tuples satisfying strict row-prefix
  mass bounds, yielding both the base ratio `2b / (4b - 1)` (from Derksen-Makam)
  and the stronger ratio `2/3` (`b = 1`), `b / (2b - 1)` (`b >= 2`) (from the
  second unit of loss).
-/

noncomputable section
namespace SecantEndpoint
open Matrix Finset SecantThreshold
open scoped Classical ComplexOrder MatrixOrder

section SimplexProjection
variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- Simplex predicate `{w : ι -> R | (forall i, 0 <= w i) /\ sum w_i = 1}`. -/
def OnSimplex (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

/-- Sum of positive parts `sum_i (x_i - t)_+`. -/
def excessSum (x : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, max (x i - t) 0

theorem continuous_excessSum (x : ι → ℝ) : Continuous (excessSum x) := by
  unfold excessSum
  fun_prop

theorem antitone_excessSum (x : ι → ℝ) : Antitone (excessSum x) := by
  intro t₁ t₂ h
  refine Finset.sum_le_sum fun i _ => ?_
  exact max_le_max (sub_le_sub_left h (x i)) le_rfl

/-- Existence and uniqueness of the simplex threshold `t` with `sum (x_i - t)_+ = sigma`. -/
theorem exists_unique_threshold (x : ι → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∃! t : ℝ, excessSum x t = σ := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty x
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  have hM_le : ∀ i, x i ≤ M := fun i => Finset.le_sup' x (Finset.mem_univ i)
  have hhi : excessSum x M = 0 := by
    unfold excessSum
    apply Finset.sum_eq_zero
    intro i _
    exact max_eq_right (sub_nonpos.mpr (hM_le i))
  have hlo : σ ≤ excessSum x (M - σ) := by
    unfold excessSum
    have hsingle : max (x i₀ - (M - σ)) 0 ≤ ∑ i, max (x i - (M - σ)) 0 :=
      Finset.single_le_sum (fun i _ => le_max_right (x i - (M - σ)) 0) (Finset.mem_univ i₀)
    have hval : max (x i₀ - (M - σ)) 0 = σ := by
      rw [← hi₀, sub_sub_cancel]
      exact max_eq_left hσ.le
    rwa [hval] at hsingle
  have hmem : σ ∈ Set.Icc (excessSum x M) (excessSum x (M - σ)) := by
    rw [hhi]; exact ⟨hσ.le, hlo⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (show M - σ ≤ M by linarith)
    (continuous_excessSum x).continuousOn hmem
  refine ⟨t, ht, ?_⟩
  intro t' ht'
  by_contra hne
  have strict_of_lt : ∀ a b : ℝ, a < b → excessSum x b = σ → excessSum x b < excessSum x a := by
    intro a b hab hb
    have hpos : ∃ i, 0 < max (x i - b) 0 := by
      by_contra! h
      have hz : excessSum x b = 0 := Finset.sum_eq_zero fun i _ =>
        le_antisymm (h i) (le_max_right _ _)
      linarith
    obtain ⟨i, hi⟩ := hpos
    have hxi : b < x i := by
      have : max (x i - b) 0 = x i - b := by
        by_contra hne'
        have := max_eq_right_iff.mp (by rcases max_choice (x i - b) 0 with h1 | h2 <;> [exact (hne' h1).elim; exact h2])
        rw [max_eq_right this] at hi
        exact lt_irrefl _ hi
      linarith
    apply Finset.sum_lt_sum (fun j _ => max_le_max (sub_le_sub_left hab.le (x j)) le_rfl)
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ x i - b),
      max_eq_left (by linarith : (0 : ℝ) ≤ x i - a)]
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [strict_of_lt t' t hlt ht]
  · linarith [strict_of_lt t t' hgt ht']

/-- Threshold `t(x, sigma)` solving `sum (x_i - t)_+ = sigma` (defined as `0` if `sigma <= 0`). -/
def threshold (x : ι → ℝ) (σ : ℝ) : ℝ :=
  if h : 0 < σ then (exists_unique_threshold x h).exists.choose else 0

theorem excessSum_threshold (x : ι → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    excessSum x (threshold x σ) = σ := by
  simp only [threshold, hσ, ↓reduceDIte]
  exact (exists_unique_threshold x hσ).exists.choose_spec

theorem threshold_unique (x : ι → ℝ) {σ t : ℝ} (hσ : 0 < σ) (ht : excessSum x t = σ) :
    t = threshold x σ :=
  (exists_unique_threshold x hσ).unique ht (excessSum_threshold x hσ)

theorem threshold_bounds (x : ι → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    let M := Finset.univ.sup' Finset.univ_nonempty x
    M - σ ≤ threshold x σ ∧ threshold x σ < M := by
  intro M
  have hM_le : ∀ i, x i ≤ M := fun i => Finset.le_sup' x (Finset.mem_univ i)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  have hsum := excessSum_threshold x hσ
  constructor
  · by_contra! hlt
    have hsingle : max (x i₀ - threshold x σ) 0 ≤ excessSum x (threshold x σ) :=
      Finset.single_le_sum (fun i _ => le_max_right (x i - threshold x σ) 0) (Finset.mem_univ i₀)
    rw [← hi₀, max_eq_left (by linarith)] at hsingle
    linarith
  · by_contra! hge
    have hz : excessSum x (threshold x σ) = 0 :=
      Finset.sum_eq_zero fun i _ => max_eq_right (by linarith [hM_le i])
    linarith

/-- Optimal simplex weights `w_i = (x_i - t)_+ / sigma`. -/
def optWeight (x : ι → ℝ) (σ : ℝ) (i : ι) : ℝ :=
  max (x i - threshold x σ) 0 / σ

theorem optWeight_nonneg (x : ι → ℝ) {σ : ℝ} (hσ : 0 < σ) (i : ι) :
    0 ≤ optWeight x σ i :=
  div_nonneg (le_max_right _ _) hσ.le

theorem optWeight_sum (x : ι → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∑ i, optWeight x σ i = 1 := by
  unfold optWeight
  rw [← Finset.sum_div]
  change excessSum x (threshold x σ) / σ = 1
  rw [excessSum_threshold x hσ, div_self hσ.ne']

theorem optWeight_onSimplex (x : ι → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    OnSimplex (optWeight x σ) :=
  ⟨optWeight_nonneg x hσ, optWeight_sum x hσ⟩

/-- Normalized smoothed-maximum objective `sum w_i x_i + (sigma / 2) (1 - sum w_i^2)`. -/
def normObj (x : ι → ℝ) (σ : ℝ) (w : ι → ℝ) : ℝ :=
  ∑ i, w i * x i + (σ / 2) * (1 - ∑ i, (w i) ^ 2)

/-- Completing-the-square strong concavity identity at the simplex projection `optWeight`. -/
theorem normObj_sub_optWeight (x : ι → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {w : ι → ℝ} (hw : OnSimplex w) :
    (σ / 2) * ∑ i, (optWeight x σ i - w i) ^ 2 ≤
      normObj x σ (optWeight x σ) - normObj x σ w := by
  set w₀ := optWeight x σ
  set t := threshold x σ
  have hw₀ : OnSimplex w₀ := optWeight_onSimplex x hσ
  have hcomp (i : ι) : 0 ≤ t + σ * w₀ i - x i ∧ (t + σ * w₀ i - x i) * w₀ i = 0 := by
    have hsw : σ * w₀ i = max (x i - t) 0 := by
      unfold w₀ optWeight t; field_simp [hσ.ne']
    rw [hsw]
    by_cases h : t ≤ x i
    · rw [max_eq_left (sub_nonneg.mpr h)]
      constructor <;> ring_nf <;> linarith
    · push Not at h
      rw [max_eq_right (sub_nonpos.mpr h.le)]
      have hw0 : w₀ i = 0 := by
        unfold w₀ optWeight; rw [max_eq_right (sub_nonpos.mpr h.le), zero_div]
      rw [hw0]
      exact ⟨by linarith, mul_zero _⟩
  have hdiff : normObj x σ w₀ - normObj x σ w =
      (σ / 2) * ∑ i, (w₀ i - w i) ^ 2 + ∑ i, (t + σ * w₀ i - x i) * w i := by
    have htsum : ∑ i, t * (w i - w₀ i) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hw.2, hw₀.2, sub_self, mul_zero]
    have hcompl : ∑ i, (t + σ * w₀ i - x i) * w₀ i = 0 :=
      Finset.sum_eq_zero fun i _ => (hcomp i).2
    have hpoint : ∑ i, (w₀ i * x i - w i * x i + (σ / 2) * (w i ^ 2 - w₀ i ^ 2)) =
        (σ / 2) * ∑ i, (w₀ i - w i) ^ 2 + ∑ i, (t + σ * w₀ i - x i) * w i -
        ∑ i, t * (w i - w₀ i) - ∑ i, (t + σ * w₀ i - x i) * w₀ i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [htsum, hcompl, sub_zero, sub_zero] at hpoint
    rw [← hpoint]
    unfold normObj
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  rw [hdiff]
  have hnn : 0 ≤ ∑ i, (t + σ * w₀ i - x i) * w i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hcomp i).1 (hw.1 i)
  linarith

theorem normObj_le_optWeight (x : ι → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {w : ι → ℝ} (hw : OnSimplex w) :
    normObj x σ w ≤ normObj x σ (optWeight x σ) := by
  have h := normObj_sub_optWeight x hσ hw
  have hnn : 0 ≤ (σ / 2) * ∑ i, (optWeight x σ i - w i) ^ 2 :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  linarith

theorem optWeight_unique (x : ι → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {w : ι → ℝ} (hw : OnSimplex w) (heq : normObj x σ w = normObj x σ (optWeight x σ)) :
    w = optWeight x σ := by
  have h := normObj_sub_optWeight x hσ hw
  rw [heq, sub_self] at h
  have hsum0 : ∑ i, (optWeight x σ i - w i) ^ 2 = 0 :=
    le_antisymm (by nlinarith) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  ext i
  have hi : (optWeight x σ i - w i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
  linarith [sq_eq_zero_iff.mp hi]

/-- Quantitative `(1 / sigma)`-Lipschitz continuity of the simplex projection weights. -/
theorem optWeight_lipschitz (x y : ι → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∑ i, (optWeight x σ i - optWeight y σ i) ^ 2 ≤
      (1 / σ ^ 2) * ∑ i, (x i - y i) ^ 2 := by
  set wx := optWeight x σ
  set wy := optWeight y σ
  have h1 := normObj_sub_optWeight x hσ (optWeight_onSimplex y hσ)
  have h2 := normObj_sub_optWeight y hσ (optWeight_onSimplex x hσ)
  have hadd : σ * ∑ i, (wx i - wy i) ^ 2 ≤ ∑ i, (x i - y i) * (wx i - wy i) := by
    have hlhs : (σ / 2) * ∑ i, (wx i - wy i) ^ 2 + (σ / 2) * ∑ i, (wy i - wx i) ^ 2 =
        σ * ∑ i, (wx i - wy i) ^ 2 := by
      have hsym : ∑ i, (wy i - wx i) ^ 2 = ∑ i, (wx i - wy i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [hsym]; ring
    have hrhs : (normObj x σ wx - normObj x σ wy) + (normObj y σ wy - normObj y σ wx) =
        ∑ i, (x i - y i) * (wx i - wy i) := by
      unfold normObj
      have hcancel : (∑ i, wx i * x i - ∑ i, wy i * x i) + (∑ i, wy i * y i - ∑ i, wx i * y i) =
          ∑ i, (x i - y i) * (wx i - wy i) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      linarith
    linarith
  have hamgm : ∑ i, (x i - y i) * (wx i - wy i) ≤
      (1 / (2 * σ)) * ∑ i, (x i - y i) ^ 2 + (σ / 2) * ∑ i, (wx i - wy i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : 0 ≤ ((x i - y i) / Real.sqrt (2 * σ) - Real.sqrt (σ / 2) * (wx i - wy i)) ^ 2 :=
      sq_nonneg _
    -- Avoid sqrt: multiply by 2 * sigma > 0!
    have hsq' : 0 ≤ ((x i - y i) - σ * (wx i - wy i)) ^ 2 := sq_nonneg _
    have hmul : 2 * σ * ((x i - y i) * (wx i - wy i)) ≤
        (x i - y i) ^ 2 + σ ^ 2 * (wx i - wy i) ^ 2 := by nlinarith
    have h2σ : 0 < 2 * σ := by linarith
    have hdiv := div_le_div_of_nonneg_right hmul h2σ.le
    have hL : 2 * σ * ((x i - y i) * (wx i - wy i)) / (2 * σ) = (x i - y i) * (wx i - wy i) := by
      field_simp [hσ.ne']
    have hR : ((x i - y i) ^ 2 + σ ^ 2 * (wx i - wy i) ^ 2) / (2 * σ) =
        1 / (2 * σ) * (x i - y i) ^ 2 + σ / 2 * (wx i - wy i) ^ 2 := by
      field_simp [hσ.ne']
    linarith
  have hhalf : (σ / 2) * ∑ i, (wx i - wy i) ^ 2 ≤ (1 / (2 * σ)) * ∑ i, (x i - y i) ^ 2 := by
    linarith
  have hres := mul_le_mul_of_nonneg_left hhalf (show (0 : ℝ) ≤ 2 / σ by positivity)
  have hL : 2 / σ * (σ / 2 * ∑ i, (wx i - wy i) ^ 2) = ∑ i, (wx i - wy i) ^ 2 := by
    field_simp [hσ.ne']
  have hR : 2 / σ * (1 / (2 * σ) * ∑ i, (x i - y i) ^ 2) = 1 / σ ^ 2 * ∑ i, (x i - y i) ^ 2 := by
    field_simp [hσ.ne']
  linarith

end SimplexProjection

section SmoothedPotential
variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- Unnormalized smoothed-maximum objective `sum w_i n_i + (sigma * p / 2) (1 - sum w_i^2)`. -/
def potObj (n : ι → ℝ) (p σ : ℝ) (w : ι → ℝ) : ℝ :=
  ∑ i, w i * n i + (σ * p / 2) * (1 - ∑ i, (w i) ^ 2)

/-- Smoothed-maximum potential `Phi(n, p, sigma)` from Section 4. -/
def Phi (n : ι → ℝ) (p σ : ℝ) : ℝ :=
  if 0 < p then potObj n p σ (optWeight (fun i => n i / p) σ)
  else Finset.univ.sup' Finset.univ_nonempty n

theorem potObj_eq_mul_normObj (n : ι → ℝ) {p : ℝ} (hp : 0 < p) (σ : ℝ) (w : ι → ℝ) :
    potObj n p σ w = p * normObj (fun i => n i / p) σ w := by
  unfold potObj normObj
  rw [mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [hp.ne']
  · ring

theorem potObj_le_Phi (n : ι → ℝ) {p σ : ℝ} (hp : 0 ≤ p) (hσ : 0 < σ)
    {w : ι → ℝ} (hw : OnSimplex w) :
    potObj n p σ w ≤ Phi n p σ := by
  rcases hp.eq_or_lt with rfl | hpos
  · simp only [Phi, lt_irrefl, ↓reduceIte, potObj, mul_zero, zero_div, zero_mul, add_zero]
    calc ∑ i, w i * n i
        ≤ ∑ i, w i * Finset.univ.sup' Finset.univ_nonempty n :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (Finset.le_sup' n (Finset.mem_univ i)) (hw.1 i)
      _ = Finset.univ.sup' Finset.univ_nonempty n := by
          rw [← Finset.sum_mul, hw.2, one_mul]
  · simp only [Phi, hpos, ↓reduceIte]
    rw [potObj_eq_mul_normObj n hpos, potObj_eq_mul_normObj n hpos]
    exact mul_le_mul_of_nonneg_left (normObj_le_optWeight _ hσ hw) hpos.le

theorem Phi_unique_maximizer (n : ι → ℝ) {p σ : ℝ} (hp : 0 < p) (hσ : 0 < σ)
    {w : ι → ℝ} (hw : OnSimplex w) (heq : potObj n p σ w = Phi n p σ) :
    w = optWeight (fun i => n i / p) σ := by
  simp only [Phi, hp, ↓reduceIte] at heq
  rw [potObj_eq_mul_normObj n hp, potObj_eq_mul_normObj n hp] at heq
  exact optWeight_unique _ hσ hw (mul_left_cancel₀ hp.ne' heq)

theorem simplex_sum_sq_le_one {w : ι → ℝ} (hw : OnSimplex w) :
    ∑ i, (w i) ^ 2 ≤ 1 := by
  have hle : ∀ i, w i ≤ 1 := fun i => by
    have := Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
    linarith [hw.2]
  calc ∑ i, (w i) ^ 2
      ≤ ∑ i, w i := Finset.sum_le_sum fun i _ => by nlinarith [hw.1 i, hle i]
    _ = 1 := hw.2

/-- Coordinatewise monotonicity of `Phi(n, p, sigma)` in `(n, p)`. -/
theorem Phi_mono {n n' : ι → ℝ} {p p' σ : ℝ} (hn : ∀ i, n i ≤ n' i)
    (hp : 0 ≤ p) (hpp' : p ≤ p') (hσ : 0 < σ) :
    Phi n p σ ≤ Phi n' p' σ := by
  rcases hp.eq_or_lt with rfl | hpos
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty n
    let w : ι → ℝ := Pi.single i₀ 1
    have hw : OnSimplex w := by
      refine ⟨fun i => ?_, by simp [w]⟩
      by_cases h : i = i₀ <;> simp [w, h]
    have hpot : potObj n' p' σ w = n' i₀ := by
      have h1 : ∑ i, w i * n' i = n' i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp [w]
        · intro i _ hne; simp [w, hne]
        · simp
      have h2 : ∑ i, (w i) ^ 2 = 1 := by
        rw [Finset.sum_eq_single i₀]
        · simp [w]
        · intro i _ hne; simp [w, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      unfold potObj; rw [h1, h2]; ring
    rw [Phi, if_neg (lt_irrefl _), hi₀]
    exact (hn i₀).trans (hpot.ge.trans (potObj_le_Phi n' hpp' hσ hw))
  · simp only [Phi, hpos, ↓reduceIte]
    set w := optWeight (fun i => n i / p) σ
    have hw := optWeight_onSimplex (fun i => n i / p) hσ
    have hsq : 0 ≤ 1 - ∑ i, (w i) ^ 2 := sub_nonneg.mpr (simplex_sum_sq_le_one hw)
    have hle : potObj n p σ w ≤ potObj n' p' σ w := by
      unfold potObj
      apply add_le_add
      · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hn i) (hw.1 i)
      · exact mul_le_mul_of_nonneg_right (by nlinarith) hsq
    exact hle.trans (potObj_le_Phi n' (hpos.le.trans hpp') hσ hw)

/-- Sandwich bounds: `max_i n_i <= Phi(n, p, sigma) <= max_i n_i + sigma * p / 2`. -/
theorem Phi_sandwich (n : ι → ℝ) {p σ : ℝ} (hp : 0 ≤ p) (hσ : 0 < σ) :
    Finset.univ.sup' Finset.univ_nonempty n ≤ Phi n p σ ∧
    Phi n p σ ≤ Finset.univ.sup' Finset.univ_nonempty n + σ * p / 2 := by
  let M := Finset.univ.sup' Finset.univ_nonempty n
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty n
  constructor
  · let w : ι → ℝ := Pi.single i₀ 1
    have hw : OnSimplex w := by
      refine ⟨fun i => ?_, by simp [w]⟩
      by_cases h : i = i₀ <;> simp [w, h]
    have hpot : potObj n p σ w = M := by
      have h1 : ∑ i, w i * n i = n i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp [w]
        · intro i _ hne; simp [w, hne]
        · simp
      have h2 : ∑ i, (w i) ^ 2 = 1 := by
        rw [Finset.sum_eq_single i₀]
        · simp [w]
        · intro i _ hne; simp [w, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      unfold potObj M; rw [h1, h2, hi₀]; ring
    exact hpot.ge.trans (potObj_le_Phi n hp hσ hw)
  · rcases hp.eq_or_lt with rfl | hpos
    · simp [Phi]
    · simp only [Phi, hpos, ↓reduceIte]
      set w := optWeight (fun i => n i / p) σ
      have hw := optWeight_onSimplex (fun i => n i / p) hσ
      have h1 : ∑ i, w i * n i ≤ M := by
        calc ∑ i, w i * n i
            ≤ ∑ i, w i * M := Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (Finset.le_sup' n (Finset.mem_univ i)) (hw.1 i)
          _ = M := by rw [← Finset.sum_mul, hw.2, one_mul]
      have h2 : 1 - ∑ i, (w i) ^ 2 ≤ 1 := by
        have : 0 ≤ ∑ i, (w i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        linarith
      unfold potObj
      exact add_le_add h1 (mul_le_of_le_one_right (by positivity) h2)

/-- Lower bound for a potential drop `Phi(n, p, sigma) - Phi(n', p - b, sigma)` by testing
the parent potential at the tail optimizer `w'`. -/
theorem Phi_drop_lower (n n' : ι → ℝ) {p p' b σ : ℝ} (hp' : 0 < p') (hb : 0 ≤ b)
    (heq : p' + b = p) (hσ : 0 < σ) :
    let w' := optWeight (fun i => n' i / p') σ
    ∑ i, w' i * (n i - n' i) + (σ * b / 2) * (1 - ∑ i, (w' i) ^ 2) ≤
      Phi n p σ - Phi n' p' σ := by
  intro w'
  have hw' := optWeight_onSimplex (fun i => n' i / p') hσ
  have hp : 0 ≤ p := by linarith
  have hparent := potObj_le_Phi n hp hσ hw'
  have htail : Phi n' p' σ = potObj n' p' σ w' := by simp [Phi, hp', w']
  rw [htail]
  have hsub : potObj n p σ w' - potObj n' p' σ w' =
      ∑ i, w' i * (n i - n' i) + (σ * b / 2) * (1 - ∑ i, (w' i) ^ 2) := by
    unfold potObj
    have hsum : ∑ i, w' i * n i - ∑ i, w' i * n' i = ∑ i, w' i * (n i - n' i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [← heq]
    linarith
  linarith

end SmoothedPotential

section PrefixRankRatios
variable {I E : Type} [Fintype I] [Fintype E]

/-- Discrete Abel summation: if every positive weight level set `P_t = {i ∈ s | t ≤ w_i}`
satisfies `gamma * |P_t| <= |J ∩ P_t|`, then `gamma * sum_{s} w_i <= sum_{J ∩ s} w_i`. -/
theorem abel_prefix_ratio [DecidableEq I] (s J : Finset I) (w : I → ℝ) (γ : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hlevel : ∀ t : ℝ, 0 < t → γ * ((s.filter fun i => t ≤ w i).card : ℝ) ≤
      (((J ∩ s).filter fun i => t ≤ w i).card : ℝ)) :
    γ * ∑ i ∈ s, w i ≤ ∑ j ∈ J ∩ s, w j := by
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨a, ha, hmin⟩ := s.exists_min_image w hne
    let w' : I → ℝ := fun i => w i - w a
    have hw' : ∀ i ∈ s.erase a, 0 ≤ w' i := fun i hi =>
      sub_nonneg.mpr (hmin i (Finset.mem_of_mem_erase hi))
    have hlev' : ∀ t : ℝ, 0 < t → γ * (((s.erase a).filter fun i => t ≤ w' i).card : ℝ) ≤
        (((J ∩ s.erase a).filter fun i => t ≤ w' i).card : ℝ) := by
      intro t ht
      have ht' : 0 < t + w a := by linarith [hw a ha]
      have hfilt1 : (s.erase a).filter (fun i => t ≤ w' i) = s.filter (fun i => t + w a ≤ w i) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_erase, w']
        constructor
        · rintro ⟨⟨_, his⟩, hle⟩; exact ⟨his, by linarith⟩
        · rintro ⟨his, hle⟩
          refine ⟨⟨?_, his⟩, by linarith⟩
          rintro rfl; linarith
      have hfilt2 : (J ∩ s.erase a).filter (fun i => t ≤ w' i) =
          (J ∩ s).filter (fun i => t + w a ≤ w i) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_erase, w']
        constructor
        · rintro ⟨⟨hiJ, _, his⟩, hle⟩; exact ⟨⟨hiJ, his⟩, by linarith⟩
        · rintro ⟨⟨hiJ, his⟩, hle⟩
          refine ⟨⟨hiJ, ?_, his⟩, by linarith⟩
          rintro rfl; linarith
      rw [hfilt1, hfilt2]
      exact hlevel (t + w a) ht'
    have hrec := ih (s.erase a) (Finset.erase_ssubset ha) w' hw' hlev'
    have hsum1 : ∑ i ∈ s.erase a, w' i = ∑ i ∈ s, w i - (s.card : ℝ) * w a := by
      rw [Finset.sum_erase_eq_sub ha]
      simp only [w', Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_self, sub_zero]
    have hsum2 : ∑ j ∈ J ∩ s.erase a, w' j = ∑ j ∈ J ∩ s, w j - ((J ∩ s).card : ℝ) * w a := by
      by_cases haJ : a ∈ J
      · have heq : J ∩ s.erase a = (J ∩ s).erase a := by ext i; simp [and_left_comm]
        rw [heq, Finset.sum_erase_eq_sub (Finset.mem_inter.mpr ⟨haJ, ha⟩)]
        simp only [w', Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_self, sub_zero]
      · have heq : J ∩ s.erase a = J ∩ s := by
          ext i; simp only [Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨hiJ, _, his⟩; exact ⟨hiJ, his⟩
          · rintro ⟨hiJ, his⟩; exact ⟨hiJ, fun h => haJ (h ▸ hiJ), his⟩
        rw [heq]
        simp only [w', Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsum1, hsum2] at hrec
    by_cases hwa0 : w a = 0
    · rw [hwa0, mul_zero, mul_zero, sub_zero, sub_zero] at hrec
      exact hrec
    · have hwa_pos : 0 < w a := lt_of_le_of_ne (hw a ha) (Ne.symm hwa0)
      have htop := hlevel (w a) hwa_pos
      have hf1 : s.filter (fun i => w a ≤ w i) = s := Finset.filter_eq_self.mpr hmin
      have hf2 : (J ∩ s).filter (fun i => w a ≤ w i) = J ∩ s :=
        Finset.filter_eq_self.mpr fun i hi => hmin i (Finset.mem_inter.mp hi).2
      rw [hf1, hf2] at htop
      nlinarith

/-- Base prefix rank ratio `2b / (4b - 1)` and stronger ratio (`2/3` for `b = 1`,
`b / (2b - 1)` for `b >= 2`) for any skew tuple satisfying strict row-prefix mass bounds
on every positive-weight level set. -/
theorem skew_prefix_rank_ratio [DecidableEq I]
    (S : E → Matrix I I ℂ) (m : ℝ) (hm : 0 < m)
    (hs : ∀ e, (S e)ᵀ = -S e)
    (hd : density S ≤ (m : ℂ) • (1 : Matrix I I ℂ))
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hpos_w : ∃ i, 0 < w i)
    (hprefix : ∀ t : ℝ, 0 < t →
      let P := Finset.univ.filter (fun i => t ≤ w i)
      P.Nonempty → ((P.card : ℝ) - 1) * m < ∑ i ∈ P, ((density S) i i).re) :
    ∃ (z : E → ℂ) (J : Finset I) (b : ℕ),
      (principal (pencil S z) J).det ≠ 0 ∧
      J.card = 2 * b ∧ 1 ≤ b ∧ 2 * b ≤ maxRank (spanSpace S) ∧
      (2 * (b : ℝ) / (4 * (b : ℝ) - 1)) * ∑ i, w i ≤ ∑ j ∈ J, w j ∧
      (if b = 1 then (2 / 3 : ℝ) else (b : ℝ) / (2 * (b : ℝ) - 1)) * ∑ i, w i ≤ ∑ j ∈ J, w j := by
  obtain ⟨z, hz⟩ := generic_pencil S
  have hskew_z : (pencil S z)ᵀ = -pencil S z := by
    simp [pencil, transpose_sum, hs, sum_neg_distrib]
  obtain ⟨J, _, he, hc, hfilt, _⟩ := greedy_rows (pencil S z) (fun _ => (0 : ℝ)) 0
    (fun _ => by simp) Finset.univ w (fun i _ => hw i)
  obtain ⟨hdet, heven⟩ := principal_invertible (pencil S z) hskew_z J he hc
  obtain ⟨b, hb_eq⟩ := heven
  have hJcard : J.card = 2 * b := by omega
  have hpencil_mem : pencil S z ∈ spanSpace S :=
    Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)
  have h2b_le : 2 * b ≤ maxRank (spanSpace S) := by
    have hrk : (pencil S z).rank = J.card := by
      have h := row_rank (pencil S z) Finset.univ
      have hres : (restrictRows (pencil S z) Finset.univ).rank = (pencil S z).rank := by
        let e : (Finset.univ : Finset I) ≃ I :=
          ⟨Subtype.val, fun i => ⟨i, Finset.mem_univ i⟩, fun ⟨_, _⟩ => rfl, fun _ => rfl⟩
        exact rank_submatrix (pencil S z) e (Equiv.refl I)
      rw [← hres, h, hc]
    rw [← hJcard, ← hrk]
    exact rank_le_maxRank hpencil_mem
  -- For every positive level set P_t, connect maxRank (submatrixSpace) to r_t = (J ∩ P_t).card.
  have hlevel_maxRank (t : ℝ) (ht : 0 < t) :
      let P := Finset.univ.filter (fun i => t ≤ w i)
      maxRank (submatrixSpace (spanSpace S) (fun i : P => i.val) id) =
        (J.filter fun i => t ≤ w i).card := by
    intro P
    rw [hfilt t]
    apply le_antisymm
    · rw [maxRank_le_iff]
      rintro _ ⟨A, hA, rfl⟩
      -- Every A in spanSpace S is pencil S y for some y : E -> C.
      have hex_y : ∃ y : E → ℂ, A = pencil S y := by
        induction hA using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨e, rfl⟩ := hx
          refine ⟨Pi.single e 1, ?_⟩
          simp [pencil, Pi.single_apply]
        | zero => exact ⟨0, by simp [pencil]⟩
        | add x y _ _ hx hy =>
          obtain ⟨yx, rfl⟩ := hx; obtain ⟨yy, rfl⟩ := hy
          exact ⟨yx + yy, by simp [pencil, add_smul, Finset.sum_add_distrib]⟩
        | smul c x _ hx =>
          obtain ⟨yx, rfl⟩ := hx
          exact ⟨c • yx, by simp [pencil, Finset.smul_sum, smul_smul]⟩
      obtain ⟨y, rfl⟩ := hex_y
      exact hz P y
    · exact rank_le_maxRank ⟨pencil S z, hpencil_mem, rfl⟩
  -- Deduce b >= 1 using a positive-weight coordinate i₀.
  have hb1 : 1 ≤ b := by
    obtain ⟨i₀, hi₀⟩ := hpos_w
    let P := Finset.univ.filter (fun i => w i₀ ≤ w i)
    have hPne : P.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    have hcr := prefix_compressionRank_le S m hm hs hd P (hprefix (w i₀) hi₀ hPne)
    have hmr := hlevel_maxRank (w i₀) hi₀
    have hle_cr := compressionRank_le_two_mul_maxRank
      (submatrixSpace (spanSpace S) (fun i : P => i.val) id)
    rw [hmr] at hle_cr
    have hcard_le : (J.filter fun i => w i₀ ≤ w i).card ≤ J.card := Finset.card_filter_le _ _
    have hPpos : 1 ≤ P.card := Finset.card_pos.mpr hPne
    omega
  have hb_real : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  -- Level-set ratio for BOTH base constant and stronger constant.
  have hlevel_base : ∀ t : ℝ, 0 < t →
      (2 * (b : ℝ) / (4 * (b : ℝ) - 1)) * ((Finset.univ.filter fun i => t ≤ w i).card : ℝ) ≤
        (((J ∩ Finset.univ).filter fun i => t ≤ w i).card : ℝ) := by
    intro t ht
    rw [Finset.inter_univ]
    set P := Finset.univ.filter (fun i => t ≤ w i)
    rcases P.eq_empty_or_nonempty with hPe | hPne
    · rw [hPe, Finset.card_empty, Nat.cast_zero, mul_zero]; positivity
    have hcr := prefix_compressionRank_le S m hm hs hd P (hprefix t ht hPne)
    set rk := (J.filter fun i => t ≤ w i).card
    have hmr : maxRank (submatrixSpace (spanSpace S) (fun i : P => i.val) id) = rk :=
      hlevel_maxRank t ht
    have hrk_pos : 0 < rk := by
      have h1 := compressionRank_le_two_mul_maxRank
        (submatrixSpace (spanSpace S) (fun i : P => i.val) id)
      have h2 : 1 ≤ P.card := Finset.card_pos.mpr hPne
      omega
    have hdm := compressionRank_le_two_mul_maxRank_sub_one rk hrk_pos
      (submatrixSpace (spanSpace S) (fun i : P => i.val) id) hmr
    have hP_le : P.card ≤ 2 * rk - 1 := hcr.trans hdm
    have hrk_le : rk ≤ 2 * b := by
      rw [← hJcard]; exact Finset.card_filter_le _ _
    have h1 : (P.card : ℝ) ≤ 2 * (rk : ℝ) - 1 := by
      have : (P.card : ℝ) ≤ ((2 * rk - 1 : ℕ) : ℝ) := by exact_mod_cast hP_le
      rw [Nat.cast_sub (by omega), Nat.cast_mul] at this
      simpa using this
    have hrk_r : (1 : ℝ) ≤ rk := by exact_mod_cast hrk_pos
    have hrk_2b : (rk : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hrk_le
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < 4 * (b : ℝ) - 1)]
    nlinarith
  have hlevel_strong : ∀ t : ℝ, 0 < t →
      (if b = 1 then (2 / 3 : ℝ) else (b : ℝ) / (2 * (b : ℝ) - 1)) *
        ((Finset.univ.filter fun i => t ≤ w i).card : ℝ) ≤
        (((J ∩ Finset.univ).filter fun i => t ≤ w i).card : ℝ) := by
    intro t ht
    rw [Finset.inter_univ]
    set P := Finset.univ.filter (fun i => t ≤ w i)
    rcases P.eq_empty_or_nonempty with hPe | hPne
    · rw [hPe, Finset.card_empty, Nat.cast_zero, mul_zero]; positivity
    have hcr := prefix_compressionRank_le S m hm hs hd P (hprefix t ht hPne)
    set rk := (J.filter fun i => t ≤ w i).card
    have hmr : maxRank (submatrixSpace (spanSpace S) (fun i : P => i.val) id) = rk :=
      hlevel_maxRank t ht
    have hrk_pos : 0 < rk := by
      have h1 := compressionRank_le_two_mul_maxRank
        (submatrixSpace (spanSpace S) (fun i : P => i.val) id)
      have h2 : 1 ≤ P.card := Finset.card_pos.mpr hPne
      omega
    have hdm := compressionRank_le_two_mul_maxRank_sub_one rk hrk_pos
      (submatrixSpace (spanSpace S) (fun i : P => i.val) id) hmr
    have hrk_le : rk ≤ 2 * b := by
      rw [← hJcard]; exact Finset.card_filter_le _ _
    split_ifs with hb_eq1
    · -- b = 1 => rk ∈ {1, 2}, P.card <= 2*rk - 1 => (2/3) * P.card <= rk.
      have hP_le : P.card ≤ 2 * rk - 1 := hcr.trans hdm
      have h3 : 2 * P.card ≤ 3 * rk := by omega
      have h3r : (2 : ℝ) * (P.card : ℝ) ≤ 3 * (rk : ℝ) := by exact_mod_cast h3
      linarith
    · -- b >= 2: either rk ∈ {1, 2} or rk >= 3 (use second unit of loss!).
      have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (b : ℝ) - 1)]
      by_cases hrk3 : 3 ≤ rk
      · have hloss2 := compressionRank_le_two_mul_maxRank_sub_two rk hrk3
          (submatrixSpace (spanSpace S) (fun i : P => i.val) id) hmr
        have hP_le : P.card ≤ 2 * rk - 2 := hcr.trans hloss2
        have h1 : (P.card : ℝ) ≤ 2 * (rk : ℝ) - 2 := by
          have : (P.card : ℝ) ≤ ((2 * rk - 2 : ℕ) : ℝ) := by exact_mod_cast hP_le
          rw [Nat.cast_sub (by omega), Nat.cast_mul] at this
          simpa using this
        have hrk_2b : (rk : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hrk_le
        nlinarith
      · have hP_le : P.card ≤ 2 * rk - 1 := hcr.trans hdm
        have h3 : 2 * P.card ≤ 3 * rk := by omega
        have h3r : (2 : ℝ) * (P.card : ℝ) ≤ 3 * (rk : ℝ) := by exact_mod_cast h3
        nlinarith
  have hbase := abel_prefix_ratio Finset.univ J w (2 * (b : ℝ) / (4 * (b : ℝ) - 1))
    (fun i _ => hw i) hlevel_base
  have hstrong := abel_prefix_ratio Finset.univ J w
    (if b = 1 then (2 / 3 : ℝ) else (b : ℝ) / (2 * (b : ℝ) - 1))
    (fun i _ => hw i) hlevel_strong
  rw [Finset.inter_univ] at hbase hstrong
  exact ⟨z, J, b, hdet, hJcard, hb1, h2b_le, hbase, hstrong⟩

end PrefixRankRatios

end SecantEndpoint
