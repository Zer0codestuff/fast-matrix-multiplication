import Kreiss.Estimates

noncomputable section
namespace Kreiss
open Real

theorem logF_series {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    HasSum (fun j : ℕ => x^(2*(j+1)) / ((j+1:ℝ)*(2*(j+1:ℝ)+1)))
      (2*(1-logF x)) := by
  have ha := (hasSum_nat_add_iff' 1).mpr
    (hasSum_log_sub_log_of_abs_lt_one (show |x| < 1 by rwa [abs_of_pos hx]))
  have hb := hasSum_pow_div_log_of_abs_lt_one (show |x^2| < 1 by rw [abs_of_pos (by positivity)]; nlinarith)
  have he : log (1-x^2) = log (1+x) + log (1-x) := by
    rw [show 1-x^2=(1+x)*(1-x) by ring,log_mul (by positivity) (by linarith)]
  simp only [Finset.sum_range_one,Nat.cast_zero,mul_zero,zero_add,div_one,mul_one,pow_one,he] at ha hb
  convert hb.sub (ha.div_const x) using 1
  · funext j
    rw [← pow_mul, pow_succ x (2*(j+1))]
    push_cast
    field_simp
    ring
  · unfold logF entropy
    field_simp
    ring

theorem lemma_5b_series {n : ℕ} (hn : 2 ≤ n) :
    log (F n) = 1 - 1/2 * ∑' j : ℕ,
      (y n)^(2*(j+1)) / ((j+1:ℝ)*(2*(j+1:ℝ)+1)) := by
  obtain ⟨h,h'⟩ := y_bounds hn
  rw [logF_eq hn, (logF_series h (by linarith)).tsum_eq]
  ring
end Kreiss
