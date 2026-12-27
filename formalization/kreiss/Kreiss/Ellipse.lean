import Kreiss.Roots

noncomputable section
namespace Kreiss
open Complex Polynomial Metric
open scoped ComplexConjugate

theorem rat_deriv (P Q : ℂ[X]) {w : ℂ} (hq : Q.eval w ≠ 0) :
    deriv (rat P Q) w =
      ((derivative P).eval w * Q.eval w - P.eval w * (derivative Q).eval w) / Q.eval w ^ 2 :=
  ((P.hasDerivAt w).div (Q.hasDerivAt w) hq).deriv

theorem Regular.rat_diff {Q : ℂ[X]} (hq : Regular Q) (P : ℂ[X]) :
    DiffContOnCl ℂ (rat P Q) (ball 0 1) := by
  apply DifferentiableOn.diffContOnCl
  rw [closure_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)]
  intro w hw
  exact ((P.hasDerivAt w).div (Q.hasDerivAt w)
    (hq w (mem_closedBall_zero_iff.mp hw))).differentiableAt.differentiableWithinAt

theorem rat_max {P Q : ℂ[X]} (hq : Regular Q) {M : ℝ}
    (h : ∀ w : ℂ, ‖w‖ = 1 → ‖rat P Q w‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖rat P Q z‖ ≤ M := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hq.rat_diff P)
  · rw [frontier_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)]
    exact fun w hw => h w (mem_sphere_zero_iff_norm.mp hw)
  · rw [closure_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)]
    exact mem_closedBall_zero_iff.mpr hz

private theorem half_plane {u v : ℂ} {B : ℝ} (hb : 0 < B) (hv : v ≠ 0)
    (h : 2 * (u/v).re < B) : ‖u‖ < ‖(B:ℂ)*v - u‖ := by
  have hh : ‖u/v‖ ^ 2 < ‖(B:ℂ) - u/v‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_sub]
    simp only [normSq_ofReal, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, conj_re]
    nlinarith
  rw [← mul_div_cancel_right₀ (B:ℂ) hv, ← sub_div, norm_div, norm_div] at hh
  exact lt_of_not_ge fun hn => (not_le_of_gt hh)
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hn (norm_nonneg v)) _)

private theorem radial {u y : ℂ} {B : ℝ} (hb : 0 < B)
    (h : ∀ v : ℂ, 1 < ‖v‖ → ‖u‖ < ‖(B:ℂ)*v - y‖) : ‖u‖ + ‖y‖ ≤ B := by
  have h' (z : ℂ) (hz : B < ‖z‖) : ‖u‖ < ‖z-y‖ := by
    have hh : 1 < ‖z / B‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb, one_lt_div hb]
      exact hz
    simpa [mul_div_cancel₀ _ (show (B:ℂ) ≠ 0 by exact_mod_cast hb.ne')] using h _ hh
  have hy : ‖y‖ ≤ B := le_of_not_gt fun hgt => (norm_nonneg u).not_gt (by simpa using h' y hgt)
  by_contra! hgt
  by_cases h0 : y = 0
  · simp [h0] at hgt
    have he := h' (‖u‖:ℂ) (by simpa using hgt)
    simp [h0] at he
  let t := ‖u‖ / ‖y‖
  have ht : 0 ≤ t := by unfold t; positivity
  have hty : t * ‖y‖ = ‖u‖ := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h0)
  have he := h' (((t+1:ℝ):ℂ)*y) (by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith)
  rw [ofReal_add, ofReal_one, add_mul, one_mul, add_sub_cancel_right,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, hty] at he
  exact lt_irrefl _ he

theorem lemma_6 {P Q : ℂ[X]} {n : ℕ} (hn : 0 < n) (hp : P.natDegree ≤ n)
    (hd : Q.natDegree ≤ n) (hq : Regular Q)
    (hg : ∀ z : ℂ, ‖z‖ = 1 → ‖rat P Q z‖ ≤ 1) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖D (rat P Q) w‖ + ‖D (rat P Q) w - (b Q n w:ℂ) * rat P Q w‖ ≤ b Q n w := by
  apply radial (hq.b_pos hn hd hw)
  intro v hv
  have hne (z : ℂ) (hz : ‖z‖ ≤ 1) : v + rat P Q z ≠ 0 := by
    intro he
    have eq := eq_neg_of_add_eq_zero_left he
    have h := rat_max hq hg hz
    rw [eq, norm_neg] at hv
    exact h.not_gt hv
  let S := C v * Q + P
  have hs : Regular S := by
    intro z hz
    have h := mul_ne_zero (hne z hz) (hq z hz)
    simpa [S, rat, add_mul, div_mul_cancel₀ _ (hq z hz)] using h
  have hs' : S.natDegree ≤ n :=
    natDegree_add_le _ _ |>.trans (max_le ((natDegree_C_mul_le _ _).trans hd) hp)
  have he : L S w = L Q w + D (rat P Q) w / (v + rat P Q w) := by
    have h1 := hq w hw.le
    have h2 := hs w hw.le
    simp only [S, eval_add, eval_mul, eval_C] at h2
    rw [L, L, D, rat_deriv P Q h1]
    simp only [S, rat, derivative_add, derivative_mul, derivative_C, zero_mul,
      zero_add, eval_add, eval_mul, eval_C]
    rw [← mul_div_cancel_right₀ v h1, ← add_div]
    field_simp
    ring
  have h := hs.b_pos hn hs' hw
  rw [b, he, add_re] at h
  rw [show (b Q n w:ℂ)*v - (D (rat P Q) w - (b Q n w:ℂ)*rat P Q w) =
    (b Q n w:ℂ)*(v + rat P Q w) - D (rat P Q) w by ring]
  apply half_plane (hq.b_pos hn hd hw) (hne w hw.le)
  unfold b
  linarith
end Kreiss
