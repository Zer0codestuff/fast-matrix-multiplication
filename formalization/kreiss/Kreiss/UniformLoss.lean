import Kreiss.Comparison

noncomputable section
namespace Kreiss
open Complex Polynomial Metric Real

theorem bernoulli_step (k : ℕ) (hk : 2 ≤ k) :
    (1 - 1/(k:ℝ))^k ≤ (1 - 1/((k:ℝ)+1))^(k+1) := by
  let a := 1 - 1/(k:ℝ)
  let b := 1 - 1/((k:ℝ)+1)
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have ha : 0 < a := sub_pos.mpr (by rw [div_lt_iff₀ (by positivity)]; linarith)
  have hb : 0 < b := sub_pos.mpr (by rw [div_lt_iff₀ (by positivity)]; linarith)
  have h := one_add_mul_le_pow (a := b/a-1)
    (by linarith [div_pos hb ha]) k
  rw [add_sub_cancel, div_pow] at h
  have he : 1/b ≤ 1 + k*(b/a-1) := by
    have hh : 0 < (k:ℝ)-1 := by linarith
    have hae : a = ((k:ℝ)-1)/k := by unfold a; field_simp
    have hbe : b = (k:ℝ)/(k+1) := by unfold b; field_simp; ring
    rw [hae,hbe]
    field_simp
    nlinarith
  have hh := (div_le_div_iff₀ hb (pow_pos ha k)).mp (he.trans h)
  rw [one_mul] at hh
  rw [pow_succ]
  exact hh

theorem bernoulli_lower (k : ℕ) (hk : 2 ≤ k) : 1/4 ≤ (1 - 1/(k:ℝ))^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => simpa using ih.trans (bernoulli_step k hk)

theorem medium_comparison {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k) (hk' : k < 2*n) :
    (2*(k:ℝ)-1)*(k+1/2) ≤ 8*(n:ℝ)*(n-1)*(k+1-n) := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  by_cases he : n = k
  · subst k
    nlinarith
  have h1 : (n:ℝ)+1 ≤ k := by exact_mod_cast (show n+1 ≤ k by omega)
  have h2 : (k:ℝ) ≤ 2*n := by exact_mod_cast hk'.le
  have h3 := mul_le_mul_of_nonneg_left (show 2 ≤ (k:ℝ)+1-n by linarith)
    (show 0 ≤ 8*(n:ℝ)*(n-1) by nlinarith)
  nlinarith [sq_le_sq₀ (Nat.cast_nonneg (α := ℝ) k) (by positivity : 0 ≤ 2*(n:ℝ)) |>.mpr h2]

theorem uniform_loss {P Q : ℂ[X]} {n k : ℕ} (h : Full P Q n) (hk : n ≤ k)
    {p : ℂ} (hp : p ∈ inside P) :
    1/(8*(n:ℝ)*(n-1)) ≤ expectation p (loss (rat P Q) k) := by
  have hn := h.hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hn.trans hk
  have hn1 : 0 < (n:ℝ)-1 := by linarith
  have hp0 := (Multiset.mem_filter.mp hp).2
  by_cases he : 1-1/(k:ℝ) ≤ ‖p‖
  · refine le_trans ?_ (lemma_10i h.hq hp k)
    have hpos : 0 ≤ 1-1/(k:ℝ) := sub_nonneg.mpr (by rw [div_le_iff₀ (by positivity)]; linarith)
    have hb := (bernoulli_lower k (hn.trans hk)).trans (pow_le_pow_left₀ hpos he k)
    rw [mul_comm 2 k, pow_mul]
    exact (show 1/(8*(n:ℝ)*(n-1)) ≤ (1/4:ℝ)^2 by
      rw [div_le_iff₀ (by positivity)]; nlinarith).trans (pow_le_pow_left₀ (by norm_num) hb 2)
  have hr : 1 ≤ (2*(k:ℝ)-1)*r₀ p := by
    have hh := (div_lt_iff₀ (by positivity : 0 < (k:ℝ))).mp
      (show 1/(k:ℝ) < 1-‖p‖ by linarith)
    rw [r₀, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith
  by_cases hl : 2*n ≤ k
  · refine le_trans ?_ (large_power_loss h hp0 hl hr)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine le_trans ?_ (lemma_10ii h hp0 hk)
  have hb := medium_comparison hn hk (by omega)
  have hkn : (n:ℝ) ≤ k := by exact_mod_cast hk
  have hd : 0 < 2*(k:ℝ)-1 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ hd
  have hh := mul_le_mul_of_nonneg_right hr
    (show 0 ≤ 8*(n:ℝ)*(n-1)*(k+1-n) by
      have : 0 < (k:ℝ)+1-n := by linarith
      positivity)
  linarith only [hh,hb]

theorem full_gap {P Q : ℂ[X]} {n k : ℕ} (h : Full P Q n) (hk : n ≤ k) :
    1/(16*(n:ℝ)) ≤ n - 1/2 - (k+1/2:ℝ) * (coeff (rat P Q) k).re := by
  refine le_trans ?_ (loss_71 h k)
  let f := fun p => expectation p (loss (rat P Q) k)
  let c := 1/(8*(n:ℝ)*(n-1))
  have hs (s : Multiset ℂ) (hs : s ≤ inside P) : (s.card:ℝ)*c ≤ (s.map f).sum := by
    induction s using Multiset.induction_on with
    | zero => simp
    | cons p s ih =>
      have hp : c ≤ f p := uniform_loss h hk (Multiset.mem_of_le hs (Multiset.mem_cons_self _ _))
      have hh := ih ((Multiset.le_cons_self _ _).trans hs)
      rw [Multiset.card_cons,Nat.cast_add,Nat.cast_one,Multiset.map_cons,Multiset.sum_cons]
      linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs _ le_rfl) (by norm_num : (0:ℝ) ≤ 1/2))
  have hn := h.hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 0 < (n:ℝ)-1 := by linarith
  rw [h.count, Nat.cast_sub (by omega), Nat.cast_one]
  unfold c
  field_simp
  norm_num
end Kreiss
