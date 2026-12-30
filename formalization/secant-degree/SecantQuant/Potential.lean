import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section
namespace SecantQuant
open Finset
open scoped Classical

/-!
# Section 2 smoothed-maximum potential and Section 6 tail-optimizer drop

Unconditional formalization of the smoothed-maximum potential `Phi(n, p)` with parameters:
- `lambdaParam K = 1 / (100 * K^2)`
- `B0 K = 100 * K^2`
- `epsParam K = 1 / (10^4 * K)`
- `sigmaParam K = (K : ℝ)⁻¹ ^ 20`

We prove:
1. Exact existence and uniqueness of the simplex projection threshold `t_* in [m - sigma, m)`.
2. Strong concavity optimality `PhiObj w + (sigma * p / 2) * ||w - w*||^2 <= PhiObj w*`.
3. Sandwich bounds `max n_i <= Phi(n, p) <= max n_i + sigma * p / 2` and coordinatewise monotonicity.
4. Support bound: only the first `L = ceil(6 / m)` columns per color can have positive weight (`H = 3 * L`).
5. Simplex projection nonexpansiveness `||w - w'||_2 <= sigma⁻¹ * ||x - x'||_2` and the
   exact Section 6 potential drop `Phi(n, p) - Phi(n', p - b) >= T - 36 * H^2 / (sigma * p)`.
-/

def lambdaParam (K : ℕ) : ℝ := 1 / (100 * (K : ℝ) ^ 2)
def B0Param (K : ℕ) : ℝ := 100 * (K : ℝ) ^ 2
def epsParam (K : ℕ) : ℝ := 1 / (10 ^ 4 * (K : ℝ))
def sigmaParam (K : ℕ) : ℝ := ((K : ℝ) ^ 20)⁻¹

lemma lambdaParam_pos {K : ℕ} (hK : 1 ≤ K) : 0 < lambdaParam K := by
  unfold lambdaParam
  have : (0 : ℝ) < K := by exact_mod_cast hK
  positivity

lemma epsParam_pos {K : ℕ} (hK : 1 ≤ K) : 0 < epsParam K := by
  unfold epsParam
  have : (0 : ℝ) < K := by exact_mod_cast hK
  positivity

lemma sigmaParam_pos {K : ℕ} (hK : 1 ≤ K) : 0 < sigmaParam K := by
  unfold sigmaParam
  have : (0 : ℝ) < K := by exact_mod_cast hK
  positivity

lemma B0Param_eq_inv_lambda {K : ℕ} (hK : 1 ≤ K) :
    B0Param K = (lambdaParam K)⁻¹ := by
  unfold B0Param lambdaParam
  have : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

section SimplexProjection
variable {I : Type*} [Fintype I] [Nonempty I]

/-- The probability simplex on `I`. -/
def InSimplex (w : I → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

/-- The smoothed-maximum objective at weights `w`. -/
def phiObj (n : I → ℝ) (p σ : ℝ) (w : I → ℝ) : ℝ :=
  (∑ i, w i * n i) + (1 / 2) * σ * p * (1 - ∑ i, w i ^ 2)

/-- The water-filling excess sum `sum_i max(0, (x_i - t) / sigma)`. -/
def excessSum (x : I → ℝ) (σ t : ℝ) : ℝ :=
  ∑ i, max 0 ((x i - t) / σ)

/-- Maximum entry of `x : I -> ℝ`. -/
def maxEntry (x : I → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x

lemma le_maxEntry (x : I → ℝ) (i : I) : x i ≤ maxEntry x :=
  Finset.le_sup' x (Finset.mem_univ i)

lemma exists_eq_maxEntry (x : I → ℝ) : ∃ i : I, x i = maxEntry x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  refine ⟨i, le_antisymm (le_maxEntry x i) ?_⟩
  exact Finset.sup'_le _ _ fun j _ => hi j (Finset.mem_univ j)

lemma continuous_excessSum (x : I → ℝ) (σ : ℝ) : Continuous (excessSum x σ) := by
  unfold excessSum
  fun_prop

omit [Nonempty I] in
lemma excessSum_antitone (x : I → ℝ) {σ : ℝ} (hσ : 0 < σ) : Antitone (excessSum x σ) := by
  intro t₁ t₂ hle
  unfold excessSum
  refine Finset.sum_le_sum fun i _ => max_le_max_left 0 ?_
  exact div_le_div_of_nonneg_right (by linarith) hσ.le

lemma excessSum_maxEntry (x : I → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    excessSum x σ (maxEntry x) = 0 := by
  unfold excessSum
  refine Finset.sum_eq_zero fun i _ => max_eq_left ?_
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_maxEntry x i)) hσ.le

lemma one_le_excessSum_sub_sigma (x : I → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    1 ≤ excessSum x σ (maxEntry x - σ) := by
  obtain ⟨i₀, hi₀⟩ := exists_eq_maxEntry x
  unfold excessSum
  calc
    (1 : ℝ) = max 0 ((x i₀ - (maxEntry x - σ)) / σ) := by
      rw [hi₀, show maxEntry x - (maxEntry x - σ) = σ by ring, div_self hσ.ne', max_eq_right zero_le_one]
    _ ≤ ∑ i, max 0 ((x i - (maxEntry x - σ)) / σ) :=
      Finset.single_le_sum (fun i _ => le_max_left (0 : ℝ) ((x i - (maxEntry x - σ)) / σ))
        (Finset.mem_univ i₀)

/-- Existence and uniqueness of the water-filling threshold `t_* in [maxEntry x - sigma, maxEntry x)`. -/
theorem existsUnique_optThreshold (x : I → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∃! t : ℝ, excessSum x σ t = 1 := by
  have hcont : ContinuousOn (excessSum x σ) (Set.Icc (maxEntry x - σ) (maxEntry x)) :=
    (continuous_excessSum x σ).continuousOn
  have hle : maxEntry x - σ ≤ maxEntry x := by linarith
  have hmem : (1 : ℝ) ∈ Set.Icc (excessSum x σ (maxEntry x)) (excessSum x σ (maxEntry x - σ)) := by
    rw [excessSum_maxEntry x hσ]
    exact ⟨zero_le_one, one_le_excessSum_sub_sigma x hσ⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' hle hcont hmem
  refine ⟨t, ht, fun t' ht' => ?_⟩
  by_contra hne
  have hstrict : ∀ a b, a < b → excessSum x σ b = 1 → excessSum x σ b < excessSum x σ a := by
    intro a b hab hb
    have hpos_ex : ∃ i : I, 0 < (x i - b) / σ := by
      by_contra hall
      push_neg at hall
      have hzero : excessSum x σ b = 0 :=
        Finset.sum_eq_zero fun i _ => max_eq_left (hall i)
      linarith
    obtain ⟨i₀, hi₀⟩ := hpos_ex
    unfold excessSum
    refine Finset.sum_lt_sum (fun i _ => max_le_max_left 0
      (div_le_div_of_nonneg_right (by linarith) hσ.le)) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    rw [max_eq_right hi₀.le]
    have hlt : (x i₀ - b) / σ < (x i₀ - a) / σ := div_lt_div_of_pos_right (by linarith) hσ
    exact lt_of_lt_of_le hlt (le_max_right 0 _)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hstrict t' t hlt ht]
  · linarith [hstrict t t' hgt ht']

/-- The unique simplex-projection threshold `t_*` for vector `x` and smoothing `sigma > 0`. -/
def optThreshold (x : I → ℝ) (σ : ℝ) : ℝ :=
  if hσ : 0 < σ then (existsUnique_optThreshold x hσ).choose else maxEntry x

/-- The optimal simplex weights `w_i = (x_i - t_*)_+ / sigma`. -/
def optWeight (x : I → ℝ) (σ : ℝ) (i : I) : ℝ :=
  max 0 ((x i - optThreshold x σ) / σ)

lemma excessSum_optThreshold (x : I → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    excessSum x σ (optThreshold x σ) = 1 := by
  unfold optThreshold
  rw [dif_pos hσ]
  exact (existsUnique_optThreshold x hσ).choose_spec.1

lemma optThreshold_eq_of_excessSum (x : I → ℝ) {σ t : ℝ} (hσ : 0 < σ)
    (ht : excessSum x σ t = 1) : optThreshold x σ = t := by
  unfold optThreshold
  rw [dif_pos hσ]
  exact ((existsUnique_optThreshold x hσ).choose_spec.2 t ht).symm

lemma optThreshold_bounds (x : I → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    maxEntry x - σ ≤ optThreshold x σ ∧ optThreshold x σ < maxEntry x := by
  have h1 := excessSum_optThreshold x hσ
  constructor
  · by_contra hlt
    push_neg at hlt
    have hgt : excessSum x σ (maxEntry x - σ) < excessSum x σ (optThreshold x σ) := by
      have hpos_ex : ∃ i : I, 0 < (x i - (maxEntry x - σ)) / σ := by
        obtain ⟨i₀, hi₀⟩ := exists_eq_maxEntry x
        refine ⟨i₀, ?_⟩
        rw [hi₀, show maxEntry x - (maxEntry x - σ) = σ by ring, div_self hσ.ne']
        exact zero_lt_one
      obtain ⟨i₀, hi₀⟩ := hpos_ex
      unfold excessSum
      refine Finset.sum_lt_sum (fun i _ => max_le_max_left 0
        (div_le_div_of_nonneg_right (by linarith) hσ.le)) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      rw [max_eq_right hi₀.le]
      exact lt_of_lt_of_le (div_lt_div_of_pos_right (by linarith) hσ) (le_max_right 0 _)
    linarith [one_le_excessSum_sub_sigma x hσ]
  · by_contra hge
    push_neg at hge
    have hle := excessSum_antitone x hσ hge
    rw [excessSum_maxEntry x hσ, h1] at hle
    linarith

lemma optWeight_mem_simplex (x : I → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    InSimplex (optWeight x σ) := by
  refine ⟨fun i => le_max_left 0 _, ?_⟩
  exact excessSum_optThreshold x hσ

/-- KKT variational inequality for the simplex projection `optWeight x σ`. -/
lemma optWeight_kkt (x : I → ℝ) {σ : ℝ} (hσ : 0 < σ) {w : I → ℝ} (hw : InSimplex w) :
    0 ≤ ∑ i, (optWeight x σ i - w i) * (x i - σ * optWeight x σ i) := by
  have hterm : ∀ i : I,
      (optWeight x σ i - w i) * optThreshold x σ ≤
        (optWeight x σ i - w i) * (x i - σ * optWeight x σ i) := by
    intro i
    unfold optWeight
    by_cases hpos : 0 ≤ (x i - optThreshold x σ) / σ
    · rw [max_eq_right hpos, mul_div_cancel₀ _ hσ.ne', sub_sub_cancel]
    · push_neg at hpos
      rw [max_eq_left hpos.le, mul_zero, sub_zero, zero_sub]
      have hxi : x i ≤ optThreshold x σ := by
        have hlt : x i - optThreshold x σ < 0 := by
          rcases div_neg_iff.mp hpos with ⟨_, h⟩ | ⟨h, _⟩
          · linarith
          · exact h
        linarith
      nlinarith [hw.1 i]
  calc
    (0 : ℝ) = (∑ i, optWeight x σ i - ∑ i, w i) * optThreshold x σ := by
      rw [(optWeight_mem_simplex x hσ).2, hw.2, sub_self, zero_mul]
    _ = ∑ i, (optWeight x σ i - w i) * optThreshold x σ := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    _ ≤ ∑ i, (optWeight x σ i - w i) * (x i - σ * optWeight x σ i) :=
      Finset.sum_le_sum fun i _ => hterm i

/-- Strong concavity optimality of `optWeight (fun i => n i / p) σ` for `phiObj`. -/
theorem phiObj_strong_optimality (n : I → ℝ) {p σ : ℝ} (hp : 0 < p) (hσ : 0 < σ)
    {w : I → ℝ} (hw : InSimplex w) :
    phiObj n p σ w + (1 / 2) * σ * p * ∑ i, (w i - optWeight (fun i => n i / p) σ i) ^ 2 ≤
      phiObj n p σ (optWeight (fun i => n i / p) σ) := by
  let x : I → ℝ := fun i => n i / p
  let wstar := optWeight x σ
  have hkkt := optWeight_kkt x hσ hw
  have hmul : 0 ≤ p * ∑ i, (wstar i - w i) * (x i - σ * wstar i) :=
    mul_nonneg hp.le hkkt
  have hident :
      phiObj n p σ wstar - phiObj n p σ w -
        (1 / 2) * σ * p * ∑ i, (w i - wstar i) ^ 2 =
      p * ∑ i, (wstar i - w i) * (x i - σ * wstar i) := by
    unfold phiObj
    have hpt : ∀ i : I,
        p * ((wstar i - w i) * (x i - σ * wstar i)) =
          (wstar i * n i - w i * n i) +
            (1 / 2) * σ * p * (w i ^ 2 - wstar i ^ 2 - (w i - wstar i) ^ 2) := by
      intro i
      have hxp : p * x i = n i := mul_div_cancel₀ (n i) hp.ne'
      calc
        p * ((wstar i - w i) * (x i - σ * wstar i))
            = (wstar i - w i) * (p * x i) - σ * p * wstar i * (wstar i - w i) := by ring
        _ = (wstar i - w i) * n i - σ * p * wstar i * (wstar i - w i) := by rw [hxp]
        _ = (wstar i * n i - w i * n i) +
              (1 / 2) * σ * p * (w i ^ 2 - wstar i ^ 2 - (w i - wstar i) ^ 2) := by ring
    have hrhs : p * ∑ i, (wstar i - w i) * (x i - σ * wstar i) =
        (∑ i, wstar i * n i - ∑ i, w i * n i) +
          (1 / 2) * σ * p * ((∑ i, w i ^ 2) - (∑ i, wstar i ^ 2) - ∑ i, (w i - wstar i) ^ 2) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    rw [hrhs]
    ring
  linarith

/-- The smoothed-maximum potential `Phi(n, p, sigma)` (zero at `p <= 0`). -/
def Phi (n : I → ℝ) (p σ : ℝ) : ℝ :=
  if 0 < p then phiObj n p σ (optWeight (fun i => n i / p) σ) else 0

theorem phiObj_le_Phi (n : I → ℝ) {p σ : ℝ} (hp : 0 < p) (hσ : 0 < σ)
    {w : I → ℝ} (hw : InSimplex w) :
    phiObj n p σ w ≤ Phi n p σ := by
  unfold Phi
  rw [ite_eq_left hp]
  have h := phiObj_strong_optimality n hp hσ hw
  have hsq : 0 ≤ (1 / 2) * σ * p * ∑ i, (w i - optWeight (fun i => n i / p) σ i) ^ 2 := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  linarith

omit [Nonempty I] in
lemma sum_sq_le_one_of_simplex {w : I → ℝ} (hw : InSimplex w) : ∑ i, w i ^ 2 ≤ 1 := by
  have hle : ∀ i : I, w i ^ 2 ≤ w i := by
    intro i
    have h1 : w i ≤ 1 := by
      calc
        w i ≤ ∑ j, w j := Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
        _ = 1 := hw.2
    nlinarith [hw.1 i]
  exact (Finset.sum_le_sum fun i _ => hle i).trans hw.2.le

/-- Sandwich bounds: `max_i n_i <= Phi(n, p, sigma) <= max_i n_i + sigma * p / 2`. -/
theorem Phi_sandwich (n : I → ℝ) {p σ : ℝ} (hp : 0 < p) (hσ : 0 < σ) :
    maxEntry n ≤ Phi n p σ ∧ Phi n p σ ≤ maxEntry n + (1 / 2) * σ * p := by
  constructor
  · obtain ⟨i₀, hi₀⟩ := exists_eq_maxEntry n
    let e : I → ℝ := fun i => if i = i₀ then 1 else 0
    have he : InSimplex e := by
      refine ⟨fun i => by unfold e; split_ifs <;> norm_num, ?_⟩
      simp [e]
    have hval : phiObj n p σ e = maxEntry n := by
      unfold phiObj
      have h1 : ∑ i, e i * n i = n i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp [e]
        · intro i _ hi; simp [e, hi]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
      have h2 : ∑ i, e i ^ 2 = 1 := by
        rw [Finset.sum_eq_single i₀]
        · simp [e]
        · intro i _ hi; simp [e, hi]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
      rw [h1, h2, hi₀]
      ring
    rw [← hval]
    exact phiObj_le_Phi n hp hσ he
  · unfold Phi
    rw [ite_eq_left hp]
    unfold phiObj
    let w := optWeight (fun i => n i / p) σ
    have hw : InSimplex w := optWeight_mem_simplex _ hσ
    have hlin : ∑ i, w i * n i ≤ maxEntry n := by
      calc
        ∑ i, w i * n i ≤ ∑ i, w i * maxEntry n :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_maxEntry n i) (hw.1 i)
        _ = (∑ i, w i) * maxEntry n := (Finset.sum_mul _ _ _).symm
        _ = maxEntry n := by rw [hw.2, one_mul]
    have hsq : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hsp : 0 ≤ (1 / 2) * σ * p := by positivity
    nlinarith

/-- Coordinatewise monotonicity of `Phi`. -/
theorem Phi_mono {n n' : I → ℝ} {p σ : ℝ} (hp : 0 < p) (hσ : 0 < σ)
    (hle : ∀ i, n i ≤ n' i) : Phi n p σ ≤ Phi n' p σ := by
  have hw := optWeight_mem_simplex (fun i => n i / p) hσ
  calc
    Phi n p σ = phiObj n p σ (optWeight (fun i => n i / p) σ) := by unfold Phi; rw [ite_eq_left hp]
    _ ≤ phiObj n' p σ (optWeight (fun i => n i / p) σ) := by
      unfold phiObj
      have hsum : ∑ i, optWeight (fun i => n i / p) σ i * n i ≤
          ∑ i, optWeight (fun i => n i / p) σ i * n' i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i) (hw.1 i)
      linarith
    _ ≤ Phi n' p σ := phiObj_le_Phi n' hp hσ hw

/-- Exact support bound for `optWeight`: any index with positive weight has `x i > maxEntry x - sigma`. -/
lemma optWeight_pos_gt {x : I → ℝ} {σ : ℝ} (hσ : 0 < σ) {i : I}
    (hpos : 0 < optWeight x σ i) : maxEntry x - σ < x i := by
  have h1 : 0 < (x i - optThreshold x σ) / σ := by
    unfold optWeight at hpos
    exact (lt_max_iff.mp hpos).resolve_left (lt_irrefl 0)
  have h2 : optThreshold x σ < x i := by
    have := (div_pos_iff.mp h1).resolve_right (by intro h; linarith)
    linarith
  exact lt_of_le_of_lt (optThreshold_bounds x hσ).1 h2

/-- Section 2 support cardinality bound: if `n` is nonnegative with total mass `3 * p`
and `sigma <= m / 2` where `m = max_i n_i / p > 0`, then strictly fewer than `6 / m`
coordinates can have positive optimal weight. -/
theorem optWeight_support_card_le {n : I → ℝ} {p σ : ℝ} (hp : 0 < p) (hσ : 0 < σ)
    (hnn : ∀ i, 0 ≤ n i) (hmass : ∑ i, n i = 3 * p)
    (hσm : σ ≤ maxEntry (fun i => n i / p) / 2) :
    ((Finset.univ.filter fun i => 0 < optWeight (fun j => n j / p) σ i).card : ℝ) <
      6 / maxEntry (fun i => n i / p) := by
  set x : I → ℝ := fun i => n i / p
  set m := maxEntry x
  set S := Finset.univ.filter fun i => 0 < optWeight x σ i
  have hm_pos : 0 < m := by
    have hsum : ∑ i, x i = 3 := by
      simp only [x, ← Finset.sum_div, hmass]
      field_simp
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by linarith : ∑ i, x i ≠ 0)
    have hxi : 0 ≤ x i₀ := div_nonneg (hnn i₀) hp.le
    have hpos : 0 < x i₀ := lt_of_le_of_ne hxi (Ne.symm hi₀)
    exact lt_of_lt_of_le hpos (le_maxEntry x i₀)
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : ∑ i, optWeight x σ i = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : i ∉ S := by rw [hemp]; simp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot ((optWeight_mem_simplex x hσ).1 i)
    linarith [(optWeight_mem_simplex x hσ).2]
  have hlt : (S.card : ℝ) * (m / 2) < ∑ i ∈ S, x i := by
    calc
      (S.card : ℝ) * (m / 2) = ∑ _i ∈ S, (m / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < ∑ i ∈ S, x i := by
        refine Finset.sum_lt_sum_of_nonempty hS_ne fun i hi => ?_
        have hpos : 0 < optWeight x σ i := (Finset.mem_filter.mp hi).2
        have hgt := optWeight_pos_gt hσ hpos
        linarith
  have hle3 : ∑ i ∈ S, x i ≤ 3 := by
    calc
      ∑ i ∈ S, x i ≤ ∑ i, x i :=
        Finset.sum_le_univ_sum_of_nonneg fun i => div_nonneg (hnn i) hp.le
      _ = 3 := by simp only [x, ← Finset.sum_div, hmass]; field_simp
  have hlt3 : (S.card : ℝ) * (m / 2) < 3 := lt_of_lt_of_le hlt hle3
  rw [lt_div_iff₀ hm_pos]
  linarith

/-- Per-color prefix cutoff `L = ceil(6 / m)` and `H = 3 * L` from Section 2:
if a color's column lengths are antitone and nonnegative with sum `<= 3 * p`, then any column
at index `k >= ceil(6 / m)` has zero optimal weight. -/
theorem optWeight_eq_zero_of_ge_L {C M : ℕ} {n : Fin C × Fin M → ℝ} {p σ : ℝ}
    (hp : 0 < p) (hσ : 0 < σ) [Nonempty (Fin C × Fin M)]
    (hnn : ∀ i, 0 ≤ n i)
    (hsort : ∀ c (j₁ j₂ : Fin M), j₁ ≤ j₂ → n (c, j₂) ≤ n (c, j₁))
    (hsum : ∀ c, ∑ j : Fin M, n (c, j) ≤ 3 * p)
    (hσm : σ ≤ maxEntry (fun i => n i / p) / 2)
    (c : Fin C) (k : Fin M)
    (hk : ⌈6 / maxEntry (fun i => n i / p)⌉₊ ≤ k.val) :
    optWeight (fun i => n i / p) σ (c, k) = 0 := by
  set x : Fin C × Fin M → ℝ := fun i => n i / p
  set m := maxEntry x
  by_contra hne
  have hpos : 0 < optWeight x σ (c, k) :=
    lt_of_le_of_ne ((optWeight_mem_simplex x hσ).1 (c, k)) (Ne.symm hne)
  have hgt : m / 2 < x (c, k) := by linarith [optWeight_pos_gt hσ hpos]
  have hm_pos : 0 < m := by
    have : 0 ≤ x (c, k) := div_nonneg (hnn _) hp.le
    by_contra hm_le
    push_neg at hm_le
    have hx_le : x (c, k) ≤ m := le_maxEntry x (c, k)
    linarith
  have hprefix : ((k.val + 1 : ℕ) : ℝ) * x (c, k) ≤ 3 := by
    let s : Finset (Fin M) := Finset.univ.filter fun j => j.val ≤ k.val
    have hcard : s.card = k.val + 1 := by
      have heq : s = Finset.Iic k := by
        ext j
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic,
          Fin.le_iff_val_le_val]
      rw [heq, Fin.card_Iic]
    calc
      ((k.val + 1 : ℕ) : ℝ) * x (c, k) = ∑ _j ∈ s, x (c, k) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ j ∈ s, x (c, j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjle : j ≤ k := Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hj).2
        exact div_le_div_of_nonneg_right (hsort c j k hjle) hp.le
      _ ≤ ∑ j : Fin M, x (c, j) :=
        Finset.sum_le_univ_sum_of_nonneg fun j => div_nonneg (hnn _) hp.le
      _ = (∑ j : Fin M, n (c, j)) / p := (Finset.sum_div _ _ _).symm
      _ ≤ 3 := (div_le_iff₀ hp).mpr (hsum c)
  have h6 : 6 / m ≤ (k.val : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hk1 : 6 / m + 1 ≤ ((k.val + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hstrict : (6 / m) * (m / 2) < ((k.val + 1 : ℕ) : ℝ) * x (c, k) := by
    have h1 : (6 / m) * (m / 2) < (6 / m) * x (c, k) :=
      mul_lt_mul_of_pos_left hgt (by positivity)
    have h2 : (6 / m) * x (c, k) ≤ ((k.val + 1 : ℕ) : ℝ) * x (c, k) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (hnn _) hp.le)
    exact lt_of_lt_of_le h1 h2
  have h3eq : (6 / m) * (m / 2) = 3 := by field_simp; ring
  linarith

/-! ## Section 6 simplex-projection nonexpansiveness and tail-optimizer drop -/

/-- Nonexpansiveness of simplex projection:
`||optWeight x sigma - optWeight y sigma||_2 <= sigma⁻¹ * ||x - y||_2`. -/
theorem optWeight_lipschitz (x y : I → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Real.sqrt (∑ i, (optWeight x σ i - optWeight y σ i) ^ 2) ≤
      σ⁻¹ * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
  let wx := optWeight x σ
  let wy := optWeight y σ
  have hx := optWeight_kkt x hσ (optWeight_mem_simplex y hσ)
  have hy := optWeight_kkt y hσ (optWeight_mem_simplex x hσ)
  have hadd : σ * ∑ i, (wx i - wy i) ^ 2 ≤ ∑ i, (wx i - wy i) * (x i - y i) := by
    have hcomb : 0 ≤ ∑ i, ((wx i - wy i) * (x i - σ * wx i) +
        (wy i - wx i) * (y i - σ * wy i)) := by
      rw [Finset.sum_add_distrib]
      exact add_nonneg hx hy
    have hpt : ∀ i : I,
        (wx i - wy i) * (x i - σ * wx i) + (wy i - wx i) * (y i - σ * wy i) =
          (wx i - wy i) * (x i - y i) - σ * (wx i - wy i) ^ 2 := by
      intro i; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum] at hcomb
    linarith
  have hcs : ∑ i, (wx i - wy i) * (x i - y i) ≤
      Real.sqrt (∑ i, (wx i - wy i) ^ 2) * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => wx i - wy i) (fun i => x i - y i)
    have h1 : 0 ≤ ∑ i, (wx i - wy i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h2 : 0 ≤ ∑ i, (x i - y i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    calc
      ∑ i, (wx i - wy i) * (x i - y i)
          ≤ Real.sqrt ((∑ i, (wx i - wy i) * (x i - y i)) ^ 2) := Real.le_sqrt_of_sq_le le_rfl
      _ ≤ Real.sqrt ((∑ i, (wx i - wy i) ^ 2) * (∑ i, (x i - y i) ^ 2)) :=
        Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (∑ i, (wx i - wy i) ^ 2) * Real.sqrt (∑ i, (x i - y i) ^ 2) :=
        Real.sqrt_mul h1 _
  set N := Real.sqrt (∑ i, (wx i - wy i) ^ 2)
  set M := Real.sqrt (∑ i, (x i - y i) ^ 2)
  have hN_nn : 0 ≤ N := Real.sqrt_nonneg _
  have hNsq : N ^ 2 = ∑ i, (wx i - wy i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hmul : σ * N ^ 2 ≤ N * M := by rw [hNsq]; exact hadd.trans hcs
  by_cases hN0 : N = 0
  · rw [hN0]; positivity
  · have hNpos : 0 < N := lt_of_le_of_ne hN_nn (Ne.symm hN0)
    have h1 : σ * N ≤ M := by nlinarith
    rw [← div_eq_inv_mul, le_div_iff₀' hσ]
    exact h1

/-- Elementary `l2 <= l1` norm inequality on finite sums. -/
lemma sqrt_sum_sq_le_sum_abs (v : I → ℝ) :
    Real.sqrt (∑ i, v i ^ 2) ≤ ∑ i, |v i| := by
  have hnn : 0 ≤ ∑ i, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨hnn, ?_⟩
  have hsq : ∑ i, v i ^ 2 = ∑ i, |v i| ^ 2 := Finset.sum_congr rfl fun i _ => (sq_abs (v i)).symm
  rw [hsq]
  have h1 : ∑ i, |v i| ^ 2 ≤ (∑ i, |v i|) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)) (abs_nonneg (v i))
  exact h1

/-- Section 6 tail-optimizer potential drop (unconditional, with explicit constant `36`):
If `0 <= n'_i <= n_i`, `sum n_i = 3 * p`, `sum (n_i - n'_i) = 3 * b`, `0 < b <= H`, and `2 * b <= p`,
then testing `Phi(n, p)` at the tail optimizer `w'` gives
`Phi(n, p) - Phi(n', p - b) >= sum_i w_i * (n_i - n'_i) - 36 * H^2 / (sigma * p)`. -/
theorem potential_tail_drop (n n' : I → ℝ) {p b H σ : ℝ}
    (hp : 0 < p) (hb : 0 < b) (hbH : b ≤ H) (h2b : 2 * b ≤ p) (hσ : 0 < σ)
    (hnn : ∀ i, 0 ≤ n i) (hle : ∀ i, n' i ≤ n i)
    (hmass : ∑ i, n i = 3 * p) (hrem : ∑ i, (n i - n' i) = 3 * b) :
    let w := optWeight (fun i => n i / p) σ
    (∑ i, w i * (n i - n' i)) - 36 * H ^ 2 / (σ * p) ≤
      Phi n p σ - Phi n' (p - b) σ := by
  intro w
  have hpb : 0 < p - b := by linarith
  let w' := optWeight (fun i => n' i / (p - b)) σ
  have hw' : InSimplex w' := optWeight_mem_simplex _ hσ
  -- Step 1: Test Phi(n, p) at the tail optimizer w'
  have hstep1 : ∑ i, w' i * (n i - n' i) ≤ Phi n p σ - Phi n' (p - b) σ := by
    have hphi_ge : phiObj n p σ w' ≤ Phi n p σ := phiObj_le_Phi n hp hσ hw'
    have hphi'_eq : Phi n' (p - b) σ = phiObj n' (p - b) σ w' := by unfold Phi; rw [ite_eq_left hpb]
    rw [hphi'_eq]
    have hdiff : phiObj n p σ w' - phiObj n' (p - b) σ w' =
        (∑ i, w' i * (n i - n' i)) + (1 / 2) * σ * b * (1 - ∑ i, w' i ^ 2) := by
      unfold phiObj
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring
    have hnonneg : 0 ≤ (1 / 2) * σ * b * (1 - ∑ i, w' i ^ 2) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (sum_sq_le_one_of_simplex hw'))
    linarith
  -- Step 2: Bound ||n/p - n'/(p-b)||_1 <= 6*b/(p-b) <= 12*H/p
  have hl1 : ∑ i, |n i / p - n' i / (p - b)| ≤ 12 * H / p := by
    have hpt : ∀ i : I,
        |n i / p - n' i / (p - b)| ≤ (n i - n' i) / (p - b) + b * n i / (p * (p - b)) := by
      intro i
      have heq : n i / p - n' i / (p - b) =
          (n i - n' i) / (p - b) - b * n i / (p * (p - b)) := by
        field_simp
        ring
      rw [heq]
      have h1 : 0 ≤ (n i - n' i) / (p - b) := div_nonneg (sub_nonneg.mpr (hle i)) hpb.le
      have h2 : 0 ≤ b * n i / (p * (p - b)) :=
        div_nonneg (mul_nonneg hb.le (hnn i)) (mul_nonneg hp.le hpb.le)
      calc
        |(n i - n' i) / (p - b) - b * n i / (p * (p - b))|
            ≤ |(n i - n' i) / (p - b)| + |b * n i / (p * (p - b))| := abs_sub _ _
        _ = (n i - n' i) / (p - b) + b * n i / (p * (p - b)) := by
          rw [abs_of_nonneg h1, abs_of_nonneg h2]
    calc
      ∑ i, |n i / p - n' i / (p - b)|
          ≤ ∑ i, ((n i - n' i) / (p - b) + b * n i / (p * (p - b))) :=
        Finset.sum_le_sum fun i _ => hpt i
      _ = (∑ i, (n i - n' i)) / (p - b) + b * (∑ i, n i) / (p * (p - b)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum]
      _ = 6 * b / (p - b) := by
        rw [hrem, hmass]
        field_simp
        ring
      _ ≤ 12 * b / p := by
        rw [div_le_div_iff₀ hpb hp]
        nlinarith
      _ ≤ 12 * H / p := div_le_div_of_nonneg_right (by linarith) hp.le
  -- Step 3: Bound ||w - w'||_2 <= 12*H / (sigma * p)
  have hwlip : Real.sqrt (∑ i, (w i - w' i) ^ 2) ≤ 12 * H / (σ * p) := by
    calc
      Real.sqrt (∑ i, (w i - w' i) ^ 2)
          ≤ σ⁻¹ * Real.sqrt (∑ i, (n i / p - n' i / (p - b)) ^ 2) :=
        optWeight_lipschitz _ _ hσ
      _ ≤ σ⁻¹ * (∑ i, |n i / p - n' i / (p - b)|) :=
        mul_le_mul_of_nonneg_left (sqrt_sum_sq_le_sum_abs _) (inv_nonneg.mpr hσ.le)
      _ ≤ σ⁻¹ * (12 * H / p) := mul_le_mul_of_nonneg_left hl1 (inv_nonneg.mpr hσ.le)
      _ = 12 * H / (σ * p) := by field_simp
  -- Step 4: Bound ||n - n'||_2 <= 3 * H
  have hdn : Real.sqrt (∑ i, (n i - n' i) ^ 2) ≤ 3 * H := by
    calc
      Real.sqrt (∑ i, (n i - n' i) ^ 2)
          ≤ ∑ i, |n i - n' i| := sqrt_sum_sq_le_sum_abs _
      _ = ∑ i, (n i - n' i) := Finset.sum_congr rfl fun i _ => abs_of_nonneg (sub_nonneg.mpr (hle i))
      _ = 3 * b := hrem
      _ ≤ 3 * H := by linarith
  -- Step 5: Cauchy-Schwarz on sum (w_i - w'_i) * (n_i - n'_i)
  have hcs : ∑ i, (w i - w' i) * (n i - n' i) ≤ 36 * H ^ 2 / (σ * p) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => w i - w' i) (fun i => n i - n' i)
    have h1 : 0 ≤ ∑ i, (w i - w' i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h2 : 0 ≤ ∑ i, (n i - n' i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    calc
      ∑ i, (w i - w' i) * (n i - n' i)
          ≤ Real.sqrt (∑ i, (w i - w' i) ^ 2) * Real.sqrt (∑ i, (n i - n' i) ^ 2) := by
        calc
          ∑ i, (w i - w' i) * (n i - n' i)
              ≤ Real.sqrt ((∑ i, (w i - w' i) * (n i - n' i)) ^ 2) := Real.le_sqrt_of_sq_le le_rfl
          _ ≤ Real.sqrt ((∑ i, (w i - w' i) ^ 2) * (∑ i, (n i - n' i) ^ 2)) :=
            Real.sqrt_le_sqrt hsq
          _ = _ := Real.sqrt_mul h1 _
      _ ≤ (12 * H / (σ * p)) * (3 * H) :=
        mul_le_mul hwlip hdn (Real.sqrt_nonneg _)
          (div_nonneg (mul_nonneg (by norm_num) (hb.le.trans hbH)) (mul_nonneg hσ.le hp.le))
      _ = 36 * H ^ 2 / (σ * p) := by ring
  have hsub : (∑ i, w i * (n i - n' i)) - (∑ i, w' i * (n i - n' i)) =
      ∑ i, (w i - w' i) * (n i - n' i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

end SimplexProjection
end SecantQuant
