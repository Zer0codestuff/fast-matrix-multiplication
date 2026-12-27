import Kreiss.Moments

noncomputable section
namespace Kreiss
open Real Nat Finset Set

theorem moment_linear (n m : ℕ) (u v : ℕ → ℝ) (b r : ℝ) :
    moment n m (fun i => u i - b*v i) r = moment n m u r - b*moment n m v r := by
  simp only [moment,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem moment_smul (n m : ℕ) (u : ℕ → ℝ) (b r : ℝ) :
    moment n m (fun i => b*u i) r = b*moment n m u r := by
  simp only [moment,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem moment_same {n : ℕ} (u : ℕ → ℝ) (hu : u n = 0) (m : ℕ) (b : ℝ) :
    (1-b)*moment n m u b = moment n (m+1) (fun i => u i - b*u (i+1)) b := by
  rw [moment_linear n (m+1) u (fun i => u (i+1)),moment_eq,moment_eq,moment_eq,pow_succ]
  linear_combination (1-b)*(1-b)^m * raw_step u hu m b

theorem moment_zero (n : ℕ) (u : ℕ → ℝ) (r : ℝ) :
    moment (n+1) 0 u r = u 0 := by
  rw [moment,sum_range_succ']
  simp [weight_zero]

theorem merge_aux {n : ℕ} (u : ℕ → ℝ) (hu : u n = 0) {m : ℕ} (hm : 0 < m)
    {a b : ℝ} (ha : a ∈ Ico (0:ℝ) 1) (hb : b ∈ Ico (0:ℝ) 1) (hab : a ≠ b) :
    ∃ c ∈ Ico (0:ℝ) 1, (1-b)*moment n m u a =
      moment n (m+1) (fun i => u i - b*u (i+1)) c := by
  let f' := fun t => (m:ℝ)*(t-b)^(m-1) *
      (raw n (m+1) u t - b*raw n (m+1) (fun i => u (i+1)) t)
  let g' := fun t => (m:ℝ)*(t-b)^(m-1)*(1-b)/(1-t)^(m+1)
  have he (x y : ℝ) (hxy : x < y) (hy : y < 1) :
      ∃ c ∈ Ioo x y, (G m b y - G m b x)*f' c =
        (H n m u b y - H n m u b x)*g' c :=
    exists_ratio_hasDerivAt_eq_ratio_slope (H n m u b) f' hxy
      (fun t _ => (H_deriv u hu m b t).continuousAt.continuousWithinAt)
      (fun t _ => H_deriv u hu m b t) (G m b) g'
      (fun t ht => (G_deriv m b t (ht.2.trans_lt hy)).continuousAt.continuousWithinAt)
      (fun t ht => G_deriv m b t (ht.2.trans hy))
  have hh : ∃ c ∈ Ico (0:ℝ) 1, c ≠ b ∧ G m b a * f' c = H n m u b a * g' c := by
    have hg : G m b b = 0 := by simp [G,hm.ne']
    have hf : H n m u b b = 0 := by simp [H,hm.ne']
    rcases lt_or_gt_of_ne hab with h|h
    · obtain ⟨c,hc,heq⟩ := he a b h hb.2
      rw [hg,hf,zero_sub,zero_sub,neg_mul,neg_mul,neg_inj] at heq
      exact ⟨c,⟨ha.1.trans hc.1.le,hc.2.trans hb.2⟩,hc.2.ne,heq⟩
    · obtain ⟨c,hc,heq⟩ := he b a h ha.2
      rw [hg,hf,sub_zero,sub_zero] at heq
      exact ⟨c,⟨hb.1.trans hc.1.le,hc.2.trans ha.2⟩,hc.1.ne',heq⟩
  obtain ⟨c,hc,hn,heq⟩ := hh
  refine ⟨c,hc,?_⟩
  have ha' := sub_pos.mpr ha.2
  have hc' := sub_pos.mpr hc.2
  have hab' := sub_ne_zero.mpr hab
  have hcb := sub_ne_zero.mpr hn
  unfold G H f' g' at heq
  rw [div_pow] at heq
  field_simp at heq
  rw [moment_linear n (m+1) u (fun i => u (i+1)),moment_eq,moment_eq,moment_eq]
  linarith only [heq]

/-- Merge a repeated geometric kernel and one more by Cauchy's mean value theorem. -/
theorem merge {n : ℕ} (u : ℕ → ℝ) (hu : u (n+1) = 0) (m : ℕ)
    {a b : ℝ} (ha : a ∈ Ico (0:ℝ) 1) (hb : b ∈ Ico (0:ℝ) 1) :
    ∃ c ∈ Ico (0:ℝ) 1, (1-b)*moment (n+1) m u a =
      moment (n+1) (m+1) (fun i => u i - b*u (i+1)) c := by
  by_cases hm : m = 0
  · subst m
    exact ⟨b,hb,by rw [← moment_same u hu, moment_zero, moment_zero]⟩
  by_cases he : a = b
  · subst a
    exact ⟨b,hb,moment_same u hu m b⟩
  exact merge_aux u hu (by omega) ha hb he
end Kreiss
