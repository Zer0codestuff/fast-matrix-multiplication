import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Convex Polygonal Envelope `F`, Threshold `L(K)`, and Inversion Bounds

Unconditional formalization of the convex polygonal cost function `F` and the
asymptotic threshold `L(K)` from Sections 1 and 7 of the manuscript:
- `f(1) = 2/3`, `f(b) = b / (2*b - 1)` for `b >= 2`
- Convex strictly decreasing polygonal envelope `F` joining `(1, 2/3)` and `(j, j/(2j-1))`
  for all integers `j >= 3`, with exact slopes `-1/30` and `-1/((2j-1)(2j+1))`
- `F(j) <= f(j)` for all `j >= 1` (including `F(2) = 19/30 < 2/3 = f(2)`)
- Supporting line lower bounds `F(x) >= (21 - x)/30` on `[1, infty)` and
  `F(x) >= x / (2*x - 1)` on `[3, infty)`
- Discrete Jensen inequality `w * F(p / w) <= sum_j f(b_j)` (Eq. 19)
- Algebraic threshold `L(K)` (`K`, `(K+30)/21`, `2*K/(K+1)`), `L(K) < 2`,
  exact bound `z * F(K / z) <= 1 -> z <= L(K)`, and quantitative perturbation bound
- Passage from the polygonal potential inequality (Eq. 19) to Theorem A (Eq. 1),
  explicit `liminf` lower bounds `21*c - 30` on `[3/2, 5/3]` and `c/(2-c)` on `[5/3, 2)`,
  and divergence at and beyond the endpoint `liminf r(d)/d >= 2`.
-/

noncomputable section

namespace SecantCubic

open Finset Filter Topology

/-- Discrete block cost function: `f(1) = 2/3`, `f(b) = b / (2*b - 1)` for `b >= 2`. -/
def blockCost : ℕ → ℝ
  | 0 => 0
  | 1 => 2 / 3
  | b => (b : ℝ) / (2 * (b : ℝ) - 1)

theorem blockCost_one : blockCost 1 = 2 / 3 := rfl

theorem blockCost_two : blockCost 2 = 2 / 3 := by
  unfold blockCost
  norm_num

theorem blockCost_of_ge_two {b : ℕ} (hb : 2 ≤ b) :
    blockCost b = (b : ℝ) / (2 * (b : ℝ) - 1) := by
  match b with
  | 0 => omega
  | 1 => omega
  | n + 2 => rfl

theorem blockCost_pos {b : ℕ} (hb : 1 ≤ b) : 0 < blockCost b := by
  rcases eq_or_lt_of_le hb with rfl | h2
  · rw [blockCost_one]; norm_num
  · rw [blockCost_of_ge_two h2]
    have hb' : (2 : ℝ) ≤ b := by exact_mod_cast h2
    exact div_pos (by linarith) (by linarith)

theorem blockCost_le_one (b : ℕ) : blockCost b ≤ 1 := by
  match b with
  | 0 => simp [blockCost]
  | 1 => rw [blockCost_one]; norm_num
  | n + 2 =>
    rw [blockCost_of_ge_two (by omega)]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [div_le_one (by push_cast; linarith)]
    push_cast; linarith

/-- Supporting affine line joining `(1, 2/3)` and `(3, 3/5)` with slope `-1/30`. -/
def line0 (x : ℝ) : ℝ := (21 - x) / 30

/-- Supporting affine line joining `(j, j/(2j-1))` and `(j+1, (j+1)/(2j+1))`
with slope `-1 / ((2j-1)(2j+1))` for integer `j >= 3`. -/
def lineJ (j : ℕ) (x : ℝ) : ℝ :=
  (2 * (j : ℝ) ^ 2 + 2 * (j : ℝ) - x) / ((2 * (j : ℝ) - 1) * (2 * (j : ℝ) + 1))

theorem line0_slope (x y : ℝ) : line0 y - line0 x = -(1 / 30 : ℝ) * (y - x) := by
  unfold line0; ring

theorem lineJ_slope (j : ℕ) (x y : ℝ) :
    lineJ j y - lineJ j x = -(1 / ((2 * (j : ℝ) - 1) * (2 * (j : ℝ) + 1))) * (y - x) := by
  unfold lineJ; ring

theorem line0_at_one : line0 1 = 2 / 3 := by unfold line0; norm_num
theorem line0_at_two : line0 2 = 19 / 30 := by unfold line0; norm_num
theorem line0_at_three : line0 3 = 3 / 5 := by unfold line0; norm_num

theorem lineJ_at_left {j : ℕ} (hj : 1 ≤ j) :
    lineJ j (j : ℝ) = (j : ℝ) / (2 * (j : ℝ) - 1) := by
  unfold lineJ
  have h1 : (2 * (j : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have h2 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

theorem lineJ_at_right {j : ℕ} (hj : 1 ≤ j) :
    lineJ j ((j : ℝ) + 1) = ((j : ℝ) + 1) / (2 * (j : ℝ) + 1) := by
  unfold lineJ
  have h1 : (2 * (j : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have h2 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- The convex decreasing polygonal envelope `F` joining `(1, 2/3)` and `(j, j/(2j-1))`
for all integers `j >= 3`. -/
def polyF (x : ℝ) : ℝ :=
  if x ≤ 3 then line0 x else lineJ ⌊x⌋₊ x

theorem polyF_of_le_three {x : ℝ} (hx : x ≤ 3) : polyF x = line0 x := by
  unfold polyF; rw [ite_eq_left hx]

theorem polyF_of_three_le {x : ℝ} (hx : 3 ≤ x) : polyF x = lineJ ⌊x⌋₊ x := by
  unfold polyF
  split_ifs with h
  · have h3 : x = 3 := le_antisymm h hx
    subst h3
    have hfl : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
    rw [hfl, line0_at_three]
    unfold lineJ; norm_num
  · rfl

theorem polyF_on_seg {j : ℕ} (hj : 3 ≤ j) {x : ℝ} (hlo : (j : ℝ) ≤ x) (hhi : x ≤ (j : ℝ) + 1) :
    polyF x = lineJ j x := by
  have hx3 : 3 ≤ x := le_trans (by exact_mod_cast hj) hlo
  rw [polyF_of_three_le hx3]
  rcases eq_or_lt_of_le hhi with rfl | hlt
  · have hfl : ⌊(j : ℝ) + 1⌋₊ = j + 1 := by
      have : (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [this, Nat.floor_natCast]
    rw [hfl]
    have hL := lineJ_at_left (j := j + 1) (by omega)
    have hR := lineJ_at_right (j := j) (by omega)
    push_cast at hL
    rw [hL, hR]
    ring
  · have hfl : ⌊x⌋₊ = j := (Nat.floor_eq_iff (by linarith)).mpr ⟨hlo, hlt⟩
    rw [hfl]

theorem polyF_at_one : polyF 1 = 2 / 3 := by
  rw [polyF_of_le_three (by norm_num), line0_at_one]

theorem polyF_at_two : polyF 2 = 19 / 30 := by
  rw [polyF_of_le_three (by norm_num), line0_at_two]

theorem polyF_at_nat_ge_three {j : ℕ} (hj : 3 ≤ j) :
    polyF (j : ℝ) = (j : ℝ) / (2 * (j : ℝ) - 1) := by
  rw [polyF_on_seg hj le_rfl (by linarith), lineJ_at_left (by omega)]

theorem polyF_le_blockCost {b : ℕ} (hb : 1 ≤ b) : polyF (b : ℝ) ≤ blockCost b := by
  rcases eq_or_lt_of_le hb with rfl | h2
  · simp [polyF_at_one, blockCost_one]
  rcases eq_or_lt_of_le (show 2 ≤ b by omega) with rfl | h3
  · rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, polyF_at_two, blockCost_two]
    norm_num
  · rw [polyF_at_nat_ge_three h3, blockCost_of_ge_two (by omega)]

/-- Key rational-curve domination: on `[j, j+1]`, the secant `lineJ j x` lies above `x/(2x-1)`. -/
theorem rational_le_lineJ {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hlo : (j : ℝ) ≤ x) (hhi : x ≤ (j : ℝ) + 1) :
    x / (2 * x - 1) ≤ lineJ j x := by
  unfold lineJ
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hd1 : 0 < 2 * x - 1 := by linarith
  have hd2 : 0 < (2 * (j : ℝ) - 1) * (2 * (j : ℝ) + 1) := by nlinarith
  rw [div_le_div_iff₀ hd1 hd2]
  have hprod : 0 ≤ (x - j) * ((j : ℝ) + 1 - x) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- On `[3, infty)`, `polyF x >= x / (2x - 1)`. -/
theorem rational_le_polyF {x : ℝ} (hx : 3 ≤ x) : x / (2 * x - 1) ≤ polyF x := by
  rw [polyF_of_three_le hx]
  have hj : 3 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hlo : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hhi : x ≤ (⌊x⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one x).le
  exact rational_le_lineJ (by omega) hlo hhi

/-- Comparison between adjacent supporting lines: `line0` vs `lineJ 3`. -/
private theorem line0_sub_lineJ3 (x : ℝ) :
    lineJ 3 x - line0 x = (1 / 210 : ℝ) * (x - 3) := by
  unfold lineJ line0; norm_num; ring

/-- Comparison between `lineJ k` and `lineJ (k+1)`. -/
private theorem lineJ_succ_sub {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    lineJ (k + 1) x - lineJ k x =
      4 / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3)) *
        (x - ((k : ℝ) + 1)) := by
  unfold lineJ
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  push_cast
  have h1 : 2 * ((k : ℝ) + 1) - 1 = 2 * (k : ℝ) + 1 := by ring
  have h2 : 2 * ((k : ℝ) + 1) + 1 = 2 * (k : ℝ) + 3 := by ring
  rw [h1, h2]
  have d1 : (2 * (k : ℝ) - 1) ≠ 0 := by linarith
  have d2 : (2 * (k : ℝ) + 1) ≠ 0 := by linarith
  have d3 : (2 * (k : ℝ) + 3) ≠ 0 := by linarith
  field_simp
  ring

private theorem lineJ_mono_right {k m : ℕ} (hk : 3 ≤ k) (hkm : k ≤ m) {x : ℝ}
    (hx : (m : ℝ) ≤ x) : lineJ k x ≤ lineJ m x := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have hxm : (m : ℝ) ≤ x := le_trans (by exact_mod_cast Nat.le_succ m) hx
    have hstep : 0 ≤ lineJ (m + 1) x - lineJ m x := by
      rw [lineJ_succ_sub (by omega)]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have hx' : (m : ℝ) + 1 ≤ x := by exact_mod_cast hx
      have hpos : 0 ≤ (4 : ℝ) /
          ((2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3)) := by
        apply div_nonneg (by norm_num)
        have : 0 < 2 * (m : ℝ) - 1 := by linarith
        have : 0 < 2 * (m : ℝ) + 1 := by linarith
        have : 0 < 2 * (m : ℝ) + 3 := by linarith
        positivity
      exact mul_nonneg hpos (by linarith)
    linarith [ih hxm]

private theorem lineJ_anti_left {m k : ℕ} (hm : 3 ≤ m) (hmk : m ≤ k) {x : ℝ}
    (hx : x ≤ (m : ℝ) + 1) : lineJ k x ≤ lineJ m x := by
  induction k, hmk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hstep : lineJ (k + 1) x - lineJ k x ≤ 0 := by
      rw [lineJ_succ_sub (by omega)]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      have hxk : x ≤ (k : ℝ) + 1 := hx.trans (by exact_mod_cast Nat.add_le_add_right hk 1)
      have hpos : 0 ≤ (4 : ℝ) /
          ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3)) := by
        apply div_nonneg (by norm_num)
        have : 0 < 2 * (k : ℝ) - 1 := by linarith
        have : 0 < 2 * (k : ℝ) + 1 := by linarith
        have : 0 < 2 * (k : ℝ) + 3 := by linarith
        positivity
      exact mul_nonpos_of_nonneg_of_nonpos hpos (by linarith)
    linarith [ih]

/-- Supporting line inequality for `line0`: `(21 - x)/30 <= polyF x` everywhere on `R`. -/
theorem line0_le_polyF (x : ℝ) : line0 x ≤ polyF x := by
  by_cases hx : x ≤ 3
  · rw [polyF_of_le_three hx]
  · push Not at hx
    rw [polyF_of_three_le hx.le]
    have h3 : 3 ≤ ⌊x⌋₊ := Nat.le_floor hx.le
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have h0 : line0 x ≤ lineJ 3 x := by
      have := line0_sub_lineJ3 x
      linarith
    exact h0.trans (lineJ_mono_right le_rfl h3 hfl)

/-- Supporting line inequality for `lineJ k`: `lineJ k x <= polyF x` everywhere for `k >= 3`. -/
theorem lineJ_le_polyF {k : ℕ} (hk : 3 ≤ k) (x : ℝ) : lineJ k x ≤ polyF x := by
  by_cases hx : x ≤ 3
  · rw [polyF_of_le_three hx]
    have h1 : lineJ k x ≤ lineJ 3 x := lineJ_anti_left le_rfl hk (by norm_num; linarith)
    have h2 : lineJ 3 x ≤ line0 x := by
      have := line0_sub_lineJ3 x
      linarith
    exact h1.trans h2
  · push Not at hx
    rw [polyF_of_three_le hx.le]
    have h3 : 3 ≤ ⌊x⌋₊ := Nat.le_floor hx.le
    have hlo : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hhi : x ≤ (⌊x⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one x).le
    rcases le_total k ⌊x⌋₊ with hle | hge
    · exact lineJ_mono_right hk hle hlo
    · exact lineJ_anti_left h3 hge hhi

/-- Every point `x` admits a supporting affine line `a * t + b` lying everywhere below `polyF`
and matching `polyF` at `x`. -/
theorem polyF_supporting_line (x : ℝ) :
    ∃ a b : ℝ, (∀ t : ℝ, a * t + b ≤ polyF t) ∧ a * x + b = polyF x := by
  by_cases hx : x ≤ 3
  · refine ⟨-1 / 30, 21 / 30, fun t => ?_, ?_⟩
    · have : (-1 / 30 : ℝ) * t + 21 / 30 = line0 t := by unfold line0; ring
      rw [this]; exact line0_le_polyF t
    · rw [polyF_of_le_three hx]; unfold line0; ring
  · push Not at hx
    let k := ⌊x⌋₊
    have hk : 3 ≤ k := Nat.le_floor hx.le
    let d : ℝ := (2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 1)
    refine ⟨-1 / d, (2 * (k : ℝ) ^ 2 + 2 * (k : ℝ)) / d, fun t => ?_, ?_⟩
    · have : (-1 / d) * t + (2 * (k : ℝ) ^ 2 + 2 * (k : ℝ)) / d = lineJ k t := by
        unfold lineJ d; ring
      rw [this]; exact lineJ_le_polyF hk t
    · rw [polyF_of_three_le hx.le]; unfold lineJ d k; ring

/-- `polyF` is convex on the entire real line (and in particular on `[1, infty)`). -/
theorem polyF_convexOn : ConvexOn ℝ (Set.Ici (1 : ℝ)) polyF := by
  refine ⟨convex_Ici 1, fun x _ y _ a b ha hb hab => ?_⟩
  obtain ⟨s, c, hle, heq⟩ := polyF_supporting_line (a * x + b * y)
  have hlin : s * (a * x + b * y) + c = a * (s * x + c) + b * (s * y + c) := by
    linear_combination -c * hab
  calc
    polyF (a • x + b • y) = s * (a * x + b * y) + c := by simpa [smul_eq_mul] using heq.symm
    _ = a * (s * x + c) + b * (s * y + c) := hlin
    _ ≤ a * polyF x + b * polyF y := by gcongr; exact hle x; exact hle y

/-- `polyF` is strictly decreasing on `R`. -/
theorem polyF_strictAnti : StrictAnti polyF := by
  intro x y hxy
  by_cases hy : y ≤ 3
  · rw [polyF_of_le_three (hxy.le.trans hy), polyF_of_le_three hy]
    unfold line0; linarith
  · push Not at hy
    have h3 : 3 ≤ ⌊y⌋₊ := Nat.le_floor hy.le
    rw [polyF_of_three_le hy.le]
    have hsup := lineJ_le_polyF h3 x
    have hslope : lineJ ⌊y⌋₊ y < lineJ ⌊y⌋₊ x := by
      have hdiff := lineJ_slope ⌊y⌋₊ x y
      have hd : 0 < (2 * (⌊y⌋₊ : ℝ) - 1) * (2 * (⌊y⌋₊ : ℝ) + 1) := by
        have : (3 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast h3
        nlinarith
      have hpos : 0 < (1 / ((2 * (⌊y⌋₊ : ℝ) - 1) * (2 * (⌊y⌋₊ : ℝ) + 1))) * (y - x) :=
        mul_pos (one_div_pos.mpr hd) (sub_pos.mpr hxy)
      linarith
    exact lt_of_lt_of_le hslope hsup

theorem polyF_gt_half {x : ℝ} (_hx : 1 ≤ x) : (1 / 2 : ℝ) < polyF x := by
  by_cases h3 : x ≤ 3
  · rw [polyF_of_le_three h3]; unfold line0; linarith
  · push Not at h3
    have hr := rational_le_polyF h3.le
    have hhalf : (1 / 2 : ℝ) < x / (2 * x - 1) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      linarith
    exact lt_of_lt_of_le hhalf hr

theorem polyF_pos {x : ℝ} (hx : 1 ≤ x) : 0 < polyF x :=
  lt_trans (by norm_num) (polyF_gt_half hx)

/-- Discrete Jensen inequality (Eq. 19): for any nonempty finite list of positive block sizes
`b_j >= 1` with sum `p` and count `w`, `w * F(p / w) <= sum_j f(b_j)`. -/
theorem jensen_blockCost {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (b : ι → ℕ) (hb : ∀ j ∈ s, 1 ≤ b j) :
    (s.card : ℝ) * polyF ((∑ j ∈ s, (b j : ℝ)) / (s.card : ℝ)) ≤
      ∑ j ∈ s, blockCost (b j) := by
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  let x := (∑ j ∈ s, (b j : ℝ)) / (s.card : ℝ)
  obtain ⟨a, c, hle, heq⟩ := polyF_supporting_line x
  have hsum : (s.card : ℝ) * (a * x + c) = ∑ j ∈ s, (a * (b j : ℝ) + c) := by
    rw [sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul]
    dsimp [x]
    field_simp
  calc
    (s.card : ℝ) * polyF x = (s.card : ℝ) * (a * x + c) := by rw [heq]
    _ = ∑ j ∈ s, (a * (b j : ℝ) + c) := hsum
    _ ≤ ∑ j ∈ s, polyF (b j : ℝ) := sum_le_sum fun j _ => hle (b j : ℝ)
    _ ≤ ∑ j ∈ s, blockCost (b j) := sum_le_sum fun j hj => polyF_le_blockCost (hb j hj)

/-- Piecewise asymptotic threshold `L(K)` from Theorem A (Eq. 1). -/
def thresholdL (K : ℝ) : ℝ :=
  if K ≤ 3 / 2 then K
  else if K ≤ 5 then (K + 30) / 21
  else 2 * K / (K + 1)

theorem thresholdL_lt_two {K : ℝ} (_hK : 0 < K) : thresholdL K < 2 := by
  unfold thresholdL
  split_ifs with h1 h2
  · linarith
  · linarith
  · rw [div_lt_iff₀ (by linarith)]
    linarith

theorem thresholdL_nonneg {K : ℝ} (hK : 0 ≤ K) : 0 ≤ thresholdL K := by
  unfold thresholdL
  split_ifs <;> positivity

theorem thresholdL_pos {K : ℝ} (hK : 0 < K) : 0 < thresholdL K := by
  unfold thresholdL
  split_ifs <;> positivity

/-- Exact threshold inequality from Section 7: `z * F(K / z) <= 1` implies `z <= L(K)`. -/
theorem threshold_from_polyF {K z : ℝ} (hz : 0 < z) (hzk : z ≤ K)
    (hF : z * polyF (K / z) ≤ 1) : z ≤ thresholdL K := by
  have h1 : z ≤ (K + 30) / 21 := by
    have hline := line0_le_polyF (K / z)
    have hm := mul_le_mul_of_nonneg_left hline hz.le
    have heq : z * line0 (K / z) = (21 * z - K) / 30 := by
      unfold line0; field_simp
    linarith
  unfold thresholdL
  split_ifs with hk1 hk2
  · exact hzk
  · exact h1
  · push Not at hk2
    have hkz : 3 ≤ K / z := by
      rw [le_div_iff₀ hz]
      linarith
    have hrat := rational_le_polyF hkz
    have hm := mul_le_mul_of_nonneg_left hrat hz.le
    have hden : 0 < 2 * K - z := by linarith
    have heq : z * ((K / z) / (2 * (K / z) - 1)) = z * K / (2 * K - z) := by
      have hne : 2 * (K / z) - 1 ≠ 0 := by
        have : 2 * (K / z) - 1 = (2 * K - z) / z := by field_simp
        rw [this]
        exact div_ne_zero hden.ne' hz.ne'
      field_simp
    rw [heq] at hm
    have hle1 : z * K / (2 * K - z) ≤ 1 := hm.trans hF
    rw [div_le_one hden] at hle1
    rw [le_div_iff₀ (by linarith)]
    linarith

/-- Quantitative stability of `z * F(K / z) <= 1 + delta -> z <= L(K) + eps`. -/
theorem threshold_perturbation {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ, 0 < z → z ≤ K → z * polyF (K / z) ≤ 1 + δ →
      z ≤ thresholdL K + ε := by
  unfold thresholdL
  split_ifs with hk1 hk2
  · exact ⟨1, one_pos, fun z _ hzk _ => by linarith⟩
  · refine ⟨(21 / 30 : ℝ) * ε, by positivity, fun z hz _ hF => ?_⟩
    have hline := line0_le_polyF (K / z)
    have hm := mul_le_mul_of_nonneg_left hline hz.le
    have heq : z * line0 (K / z) = (21 * z - K) / 30 := by unfold line0; field_simp
    linarith
  · push Not at hk2
    refine ⟨min ((K - 5) / 5) (ε / 2), lt_min (by linarith) (by linarith), fun z hz hzk hF => ?_⟩
    set δ := min ((K - 5) / 5) (ε / 2)
    have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ1 : δ ≤ (K - 5) / 5 := min_le_left _ _
    have hδ2 : δ ≤ ε / 2 := min_le_right _ _
    have hlin : z ≤ (K + 30 + 30 * δ) / 21 := by
      have hline := line0_le_polyF (K / z)
      have hm := mul_le_mul_of_nonneg_left hline hz.le
      have heq : z * line0 (K / z) = (21 * z - K) / 30 := by unfold line0; field_simp
      linarith
    have hkz : 3 ≤ K / z := by
      rw [le_div_iff₀ hz]
      linarith
    have hrat := rational_le_polyF hkz
    have hm := mul_le_mul_of_nonneg_left hrat hz.le
    have hden : 0 < 2 * K - z := by linarith
    have heq : z * ((K / z) / (2 * (K / z) - 1)) = z * K / (2 * K - z) := by
      have hne : 2 * (K / z) - 1 ≠ 0 := by
        have : 2 * (K / z) - 1 = (2 * K - z) / z := by field_simp
        rw [this]
        exact div_ne_zero hden.ne' hz.ne'
      field_simp
    rw [heq] at hm
    have hle : z * K / (2 * K - z) ≤ 1 + δ := hm.trans hF
    rw [div_le_iff₀ hden] at hle
    have hzbound : z ≤ 2 * K * (1 + δ) / (K + 1 + δ) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have hdiff : 2 * K * (1 + δ) / (K + 1 + δ) - 2 * K / (K + 1) ≤ 2 * δ := by
      have hd1 : 0 < K + 1 + δ := by linarith
      have hd2 : 0 < K + 1 := by linarith
      have hsub : 2 * K * (1 + δ) / (K + 1 + δ) - 2 * K / (K + 1) =
          2 * K * K * δ / ((K + 1 + δ) * (K + 1)) := by
        field_simp; ring
      rw [hsub, div_le_iff₀ (mul_pos hd1 hd2)]
      have hKK : K * K ≤ (K + 1 + δ) * (K + 1) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hKK (by linarith : 0 ≤ 2 * δ)
      linarith
    linarith

/-- Monotonicity of `w * F(p / w)` when tightening `W <= w <= p <= K * d`. -/
theorem polyF_monotone_tighten {W w p Kd : ℝ} (hW : 0 < W) (hWw : W ≤ w)
    (hwp : w ≤ p) (hpKd : p ≤ Kd) :
    W * polyF (Kd / W) ≤ w * polyF (p / w) := by
  have hw : 0 < w := lt_of_lt_of_le hW hWw
  have h1 : p / w ≤ Kd / W := by
    calc
      p / w ≤ Kd / w := div_le_div_of_nonneg_right hpKd hw.le
      _ ≤ Kd / W := div_le_div_of_nonneg_left (by linarith) hW hWw
  have hF : polyF (Kd / W) ≤ polyF (p / w) := polyF_strictAnti.antitone h1
  have hFpos : 0 ≤ polyF (Kd / W) := (polyF_pos ((one_le_div hW).mpr (by linarith))).le
  calc
    W * polyF (Kd / W) ≤ w * polyF (Kd / W) := mul_le_mul_of_nonneg_right hWw hFpos
    _ ≤ w * polyF (p / w) := mul_le_mul_of_nonneg_left hF hw.le

/-- Polygonal potential bound (Eq. 19) stated abstractly for any worst-block-count function `W`. -/
def PolygonalBound (W : ℕ → ℕ → ℕ) : Prop :=
  ∀ q : ℝ, 1 < q → ∀ η : ℝ, 0 < η → ∃ p₀ : ℕ, ∀ p d : ℕ, 1 ≤ p →
    ∃ w : ℕ, W p d ≤ w ∧ w ≤ p ∧ (1 ≤ W p d → 1 ≤ w) ∧
      (1 ≤ w → (w : ℝ) * polyF ((p : ℝ) / (w : ℝ)) ≤
        (d : ℝ) ^ (1 - 1 / q) * (3 * (p : ℝ)) ^ q⁻¹ + η * (p : ℝ) + (p₀ : ℝ))

/-- Uniform asymptotic upper bound `W(p, d) <= (L(K) + eps) * d` for all `p <= K * d` (Eq. 1). -/
def CubicThreshold (W : ℕ → ℕ → ℕ) : Prop :=
  ∀ K : ℝ, 0 < K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ d : ℕ in atTop, ∀ p : ℕ, (p : ℝ) ≤ K * (d : ℝ) →
      (W p d : ℝ) ≤ (thresholdL K + ε) * (d : ℝ)

/-- Passage from the polygonal potential bound (Eq. 19) to Theorem A's threshold `L(K)` (Eq. 1). -/
theorem polygonal_to_threshold {W : ℕ → ℕ → ℕ} (hW0 : ∀ d, W 0 d = 0)
    (hpoly : PolygonalBound W) : CubicThreshold W := by
  intro K hK ε hε
  obtain ⟨δ, hδ, hstab⟩ := threshold_perturbation hK hε
  let C := 3 * K + 1
  have hC : 0 < C := by unfold C; positivity
  have ht : Tendsto (fun q : ℝ => C ^ q⁻¹ + q⁻¹ * K) atTop (𝓝 1) := by
    have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
    simpa using ((tendsto_const_nhds (x := C)).rpow hi (.inl hC.ne')).add (hi.mul_const K)
  obtain ⟨q, hq, hqb⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    (ht.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + δ / 2 by linarith)))).exists
  have hq0 : 0 < q := by linarith
  obtain ⟨p₀, hp₀⟩ := hpoly q hq q⁻¹ (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((p₀ : ℝ) / (δ / 2))),
    eventually_ge_atTop 1] with d hd hd1
  intro p hpk
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · rw [hW0]
    simp only [Nat.cast_zero]
    exact mul_nonneg (by linarith [thresholdL_nonneg hK.le]) hd0.le
  rcases Nat.eq_zero_or_pos (W p d) with hWz | hWpos
  · rw [hWz]
    simp only [Nat.cast_zero]
    exact mul_nonneg (by linarith [thresholdL_nonneg hK.le]) hd0.le
  obtain ⟨w, hWw, hwp, hw1, hbound⟩ := hp₀ p d hp_pos
  have hwpos : 1 ≤ w := hw1 hWpos
  have hW_real : (0 : ℝ) < W p d := by exact_mod_cast hWpos
  have htight := polyF_monotone_tighten (W := (W p d : ℝ)) (w := (w : ℝ)) (p := (p : ℝ))
    (Kd := K * (d : ℝ)) hW_real (Nat.cast_le.mpr hWw) (Nat.cast_le.mpr hwp) hpk
  have hb := hbound hwpos
  have hcap : (d : ℝ) ^ (1 - 1 / q) * (3 * (p : ℝ)) ^ q⁻¹ ≤ C ^ q⁻¹ * (d : ℝ) := by
    calc
      (d : ℝ) ^ (1 - 1 / q) * (3 * (p : ℝ)) ^ q⁻¹
          ≤ (d : ℝ) ^ (1 - 1 / q) * (C * (d : ℝ)) ^ q⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        unfold C; linarith
      _ = C ^ q⁻¹ * (d : ℝ) := by
        rw [Real.mul_rpow hC.le hd0.le, mul_left_comm, ← Real.rpow_add hd0,
          show 1 - 1 / q + q⁻¹ = 1 by rw [one_div]; ring, Real.rpow_one]
  change (p₀ : ℝ) / (δ / 2) < (d : ℝ) at hd
  have hp0d : (p₀ : ℝ) < (d : ℝ) * (δ / 2) := (div_lt_iff₀ (by positivity)).mp hd
  have hcomb : (W p d : ℝ) * polyF (K * (d : ℝ) / (W p d : ℝ)) ≤ (1 + δ) * (d : ℝ) := by
    change C ^ q⁻¹ + q⁻¹ * K < 1 + δ / 2 at hqb
    have hqmul : (C ^ q⁻¹ + q⁻¹ * K) * (d : ℝ) < (1 + δ / 2) * (d : ℝ) :=
      mul_lt_mul_of_pos_right hqb hd0
    have hpk' : q⁻¹ * (p : ℝ) ≤ q⁻¹ * (K * (d : ℝ)) :=
      mul_le_mul_of_nonneg_left hpk (by positivity)
    linarith only [htight, hb, hcap, hp0d, hqmul, hpk']
  let z := (W p d : ℝ) / (d : ℝ)
  have hz0 : 0 < z := div_pos hW_real hd0
  have hzk : z ≤ K := by
    dsimp [z]
    rw [div_le_iff₀ hd0]
    exact le_trans (by exact_mod_cast hWw.trans hwp) hpk
  have hFz : z * polyF (K / z) ≤ 1 + δ := by
    have hdiv : K / z = K * (d : ℝ) / (W p d : ℝ) := by
      dsimp [z]; field_simp
    rw [hdiv]
    dsimp [z]
    rw [div_mul_eq_mul_div, div_le_iff₀ hd0]
    exact hcomb
  have hzle := hstab z hz0 hzk hFz
  dsimp [z] at hzle
  exact (div_le_iff₀ hd0).mp hzle

/-- Exact inverse threshold checks for Theorem A:
- For `c in [3/2, 5/3]` and `0 < K < 21*c - 30`, `thresholdL K < c`. -/
theorem thresholdL_lt_of_mid {c K : ℝ} (hc1 : 3 / 2 ≤ c) (hc2 : c ≤ 5 / 3)
    (_hK0 : 0 < K) (hK : K < 21 * c - 30) : thresholdL K < c := by
  unfold thresholdL
  split_ifs with h1 h2
  · rcases eq_or_lt_of_le hc1 with rfl | hlt
    · linarith
    · linarith
  · linarith
  · exfalso; linarith

/-- For `c in [5/3, 2)` and `0 < K < c / (2 - c)`, `thresholdL K < c`. -/
theorem thresholdL_lt_of_high {c K : ℝ} (hc1 : 5 / 3 ≤ c) (hc2 : c < 2)
    (_hK0 : 0 < K) (hK : K < c / (2 - c)) : thresholdL K < c := by
  unfold thresholdL
  split_ifs with h1 h2
  · linarith
  · rcases eq_or_lt_of_le hc1 with rfl | hlt
    · have : K < 5 := by linarith [show (5 / 3 : ℝ) / (2 - 5 / 3) = 5 by norm_num]
      linarith
    · linarith
  · rw [div_lt_iff₀ (by linarith)]
    have hmul : K * (2 - c) < c := (lt_div_iff₀ (by linarith)).mp hK
    linarith

/-- Inversion principle: if `W` satisfies `CubicThreshold W` and `L(K) < c`, then
eventually `W(p, d) <= floor(c * d)` for all `p <= K * d`. -/
theorem inversion_eventually {W : ℕ → ℕ → ℕ} (hT : CubicThreshold W)
    {K c : ℝ} (hK : 0 < K) (hLc : thresholdL K < c) :
    ∀ᶠ d : ℕ in atTop, ∀ p : ℕ, (p : ℝ) ≤ K * (d : ℝ) → W p d ≤ ⌊c * (d : ℝ)⌋₊ := by
  filter_upwards [hT K hK (c - thresholdL K) (sub_pos.mpr hLc)] with d hd
  intro p hp
  apply Nat.le_floor
  have := hd p hp
  linarith

/-- Endpoint divergence: if `liminf r(d)/d >= 2` (formulated as eventually `r(d) >= c * d`
for every `c < 2`), then for every `K > 0`, eventually `W(p, d) <= r(d)` for all `p <= K * d`. -/
theorem endpoint_eventually {W : ℕ → ℕ → ℕ} (hT : CubicThreshold W)
    {r : ℕ → ℕ} (hr : ∀ c : ℝ, c < 2 → ∀ᶠ d : ℕ in atTop, c * (d : ℝ) ≤ (r d : ℝ))
    {K : ℝ} (hK : 0 < K) :
    ∀ᶠ d : ℕ in atTop, ∀ p : ℕ, (p : ℝ) ≤ K * (d : ℝ) → W p d ≤ r d := by
  let c := (thresholdL K + 2) / 2
  have hLc : thresholdL K < c := by dsimp [c]; linarith [thresholdL_lt_two hK]
  have hc2 : c < 2 := by dsimp [c]; linarith [thresholdL_lt_two hK]
  filter_upwards [inversion_eventually hT hK hLc, hr c hc2] with d hW hrd
  intro p hp
  exact (hW p hp).trans (Nat.floor_le_of_le hrd)

end SecantCubic
