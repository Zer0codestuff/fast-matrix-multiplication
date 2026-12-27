import Kreiss.Constants
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace Kreiss
open Real Set

def entropy (x : ℝ) :=
  (1+x)*log (1+x) - (1-x)*log (1-x)

private theorem grows {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (h : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hd : ∀ x ∈ Ioo a b, 0 < deriv f x) : f a < f b := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (by rw [interior_Icc]; exact hd) (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab

theorem entropy_deriv {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/3) :
    HasDerivAt entropy (2 + log (1+x) + log (1-x)) x := by
  have ha := (hasDerivAt_id' x).const_add 1
  have hb := (hasDerivAt_id' x).const_sub 1
  refine ((ha.fun_mul (ha.log (by linarith))).fun_sub
    (hb.fun_mul (hb.log (by linarith)))).congr_deriv ?_
  have h1 : 0 < 1-x := by linarith
  field_simp
  ring

theorem entropy_upper {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/3) : entropy x < 2*x := by
  let f := fun t => 2*t - entropy t
  have hd (t : ℝ) (ht : t ∈ Icc 0 x) : HasDerivAt f
      (2*1 - (2 + log (1+t) + log (1-t))) t :=
    ((hasDerivAt_id' t).const_mul 2).fun_sub (entropy_deriv ht.1 (ht.2.trans hx'))
  have h : f 0 < f x := by
    refine grows hx (fun t ht => (hd t ht).differentiableAt) ?_
    intro t ht
    rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
    have ht1 := ht.1
    have ht2 := ht.2
    linarith [log_lt_sub_one_of_pos (show 0 < 1+t by linarith) (by linarith),
      log_le_sub_one_of_pos (show 0 < 1-t by linarith)]
  have he : entropy 0 = 0 := by simp [entropy]
  unfold f at h
  linarith

def logRatio (x : ℝ) := log (1+x) - log (1-x) - 2*x

theorem logRatio_deriv {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/3) :
    HasDerivAt logRatio (2*x^2/(1-x^2)) x := by
  have h1 : 0 < 1-x := by linarith
  have h2 : 0 < 1-x^2 := by nlinarith
  refine (((((hasDerivAt_id' x).const_add 1).log (by positivity)).fun_sub
    (((hasDerivAt_id' x).const_sub 1).log h1.ne')).fun_sub
    ((hasDerivAt_id' x).const_mul 2)).congr_deriv ?_
  field_simp
  ring

theorem logRatio_bounds {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/3) :
    0 < logRatio x ∧ logRatio x < 8/11*x^3 := by
  have he : logRatio 0 = 0 := by simp [logRatio]
  have hd (t : ℝ) (ht : t ∈ Icc 0 x) := logRatio_deriv ht.1 (ht.2.trans hx')
  constructor
  · rw [← he]
    apply grows hx (fun t ht => (hd t ht).differentiableAt)
    intro t ht
    have ht1 := ht.1
    have ht2 := ht.2
    rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
    exact div_pos (by positivity) (by nlinarith)
  let f := fun t => 2/3*t^3 + 9/20*t^5 - logRatio t
  have hf (t : ℝ) (ht : t ∈ Icc 0 x) : HasDerivAt f
      (2*t^2+9/4*t^4 - 2*t^2/(1-t^2)) t := by
    refine (((((hasDerivAt_id' t).fun_pow 3).const_mul (2/3)).fun_add
      (((hasDerivAt_id' t).fun_pow 5).const_mul (9/20))).fun_sub (hd t ht)).congr_deriv ?_
    norm_num
    ring
  have hh : f 0 < f x := by
    apply grows hx (fun t ht => (hf t ht).differentiableAt)
    intro t ht
    have ht1 := ht.1
    have ht2 := ht.2
    rw [(hf t (Ioo_subset_Icc_self ht)).deriv, sub_pos,
      div_lt_iff₀ (show 0 < 1-t^2 by nlinarith)]
    linarith only [mul_pos (pow_pos ht1 4) (show 0 < 1-9*t^2 by nlinarith)]
  unfold f at hh
  rw [he] at hh
  nlinarith [mul_nonneg (pow_nonneg hx.le 3) (show 0 ≤ 1-9*x^2 by nlinarith),pow_pos hx 3]

def logF (x : ℝ) := entropy x / (2*x)

theorem logF_deriv {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/3) :
    HasDerivAt logF (-logRatio x/(2*x^2)) x := by
  refine ((entropy_deriv hx.le hx').fun_div ((hasDerivAt_id' x).const_mul 2)
    (by positivity)).congr_deriv ?_
  unfold entropy logRatio
  field_simp
  ring

theorem logF_diff {x y : ℝ} (hx : 0 < x) (hy : y ≤ 1/3) (hxy : x < y) :
    0 < logF x - logF y ∧ logF x - logF y < 2/11*(y^2-x^2) := by
  have hd (t : ℝ) (ht : t ∈ Icc x y) := logF_deriv (hx.trans_le ht.1) (ht.2.trans hy)
  constructor
  · apply sub_pos.mpr
    apply strictAntiOn_of_deriv_neg (convex_Icc x y)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) _
      (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy
    rw [interior_Icc]
    intro t ht
    have ht1 := hx.trans ht.1
    rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (logRatio_bounds ht1 (ht.2.le.trans hy)).1)
      (by positivity)
  let f := fun t => logF t + 2/11*t^2
  have hf (t : ℝ) (ht : t ∈ Icc x y) := (hd t ht).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul (2/11))
  have hh : f x < f y := by
    apply grows hxy (fun t ht => (hf t ht).differentiableAt)
    intro t ht
    have ht1 := hx.trans ht.1
    rw [(hf t (Ioo_subset_Icc_self ht)).deriv]
    norm_num
    field_simp
    linarith [(logRatio_bounds ht1 (ht.2.le.trans hy)).2]
  unfold f at hh
  linarith
end Kreiss
