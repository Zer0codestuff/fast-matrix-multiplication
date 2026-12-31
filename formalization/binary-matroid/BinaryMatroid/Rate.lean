module

public import BinaryMatroid.Growing

@[expose] public section
noncomputable section
namespace BinaryMatroid.ReedSolomon
open Filter Topology

def rate (n : ℕ) := Real.sqrt n / (Real.log n)^2

theorem rate_large : Tendsto rate atTop atTop := by
  have H := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at H
  have h : Tendsto (fun x : ℝ => (Real.log x)^2 / Real.sqrt x) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨H,?_⟩
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_pos (sq_pos_of_pos (Real.log_pos hx)) (Real.sqrt_pos.mpr (by linarith))
  unfold rate
  simpa [Function.comp_def,inv_div] using
    (tendsto_inv_nhdsGT_zero.comp h).comp (tendsto_natCast_atTop_atTop (R := ℝ))

def constant (c δ ε : ℝ) :=
  c * δ * (ε/2)^((3:ℝ)/2) * (Real.log 2)^2 / 8

theorem constant_pos {c δ ε : ℝ} (hc : 0 < c) (hd : 0 < δ) (he : 0 < ε) :
    0 < constant c δ ε := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold constant
  positivity

theorem compare {c δ ε : ℝ} {n h : ℕ} (hc : 0 < c) (hd : 0 < δ) (he : 0 < ε)
    (hh : 2 ≤ h) (fit : size h ≤ n) :
    constant c δ ε * rate n ≤ exponent c δ ε h / ((8*h*2^h:ℕ):ℝ) * n := by
  have hp : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n from lt_of_lt_of_le (by unfold size; positivity) fit)
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hpow : (2:ℝ)^h ≤ n := by
    have := (Nat.le_mul_of_pos_left (2^h) (show 0 < h * 2^h by positivity)).trans fit
    exact_mod_cast this
  have logle := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at logle
  have hlog : 0 < Real.log n := lt_of_lt_of_le (by positivity) logle
  have hfit : (h:ℝ)*(2^h)^2 ≤ n := by
    rw [sq,← mul_assoc]
    exact_mod_cast fit
  have hs := Real.sqrt_le_sqrt hfit
  rw [Real.sqrt_mul hp.le,Real.sqrt_sq (by positivity)] at hs
  have hs' : Real.sqrt n * (Real.sqrt h * 2^h) ≤ n :=
    (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)).trans (Real.mul_self_sqrt hn.le).le
  have hrat : (Real.log 2)^2 * rate n ≤ (n:ℝ)/((h:ℝ)^2 * (Real.sqrt h * 2^h)) := by
    unfold rate
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = Real.sqrt n * (Real.sqrt h * 2^h) * ((h:ℝ)*Real.log 2)^2 := by ring
      _ ≤ _ := mul_le_mul hs' (pow_le_pow_left₀ (by positivity) logle 2) (sq_nonneg _) hn.le
  have hpow' : (h:ℝ)^((3:ℝ)/2) = h * Real.sqrt h := by
    rw [Real.sqrt_eq_rpow,show (3:ℝ)/2 = 1+1/2 by norm_num,Real.rpow_add hp,Real.rpow_one]
  unfold constant exponent
  push_cast
  rw [← div_div ε 2 (h:ℝ),Real.div_rpow (by positivity) hp.le,hpow']
  calc
    _ = (c * δ * (ε/2)^((3:ℝ)/2) / 8) * ((Real.log 2)^2 * rate n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrat (by positivity)
    _ = _ := by ring

end BinaryMatroid.ReedSolomon
