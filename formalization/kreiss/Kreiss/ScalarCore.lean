import Kreiss.Estimates
import Kreiss.UniformLoss

noncomputable section
namespace Kreiss
open Complex Polynomial Metric Real
open scoped ComplexConjugate

theorem phase_exists (c : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ (u*c).re = ‖c‖ := by
  by_cases hc : c = 0
  · exact ⟨1,by simp,by simp [hc]⟩
  refine ⟨conj c / ‖c‖,?_,?_⟩
  · rw [norm_div,norm_conj,Complex.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hc)]
  · rw [div_mul_eq_mul_div,Complex.conj_mul', sq, mul_div_cancel_right₀,
      Complex.ofReal_re]
    exact_mod_cast norm_ne_zero_iff.mpr hc

theorem coeff_scale (u : ℂ) (g : ℂ → ℂ) (k : ℕ) :
    coeff (fun z => u*g z) k = u * coeff g k := by
  have he : mode k (fun z => u*g z) = fun w => u • mode k g w := by
    funext w
    simp only [mode, smul_eq_mul]
    ring
  rw [coeff, he, Avg, circleAverage_fun_smul]
  rfl

theorem gap_re {P Q : ℂ[X]} {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k)
    (hp : P.natDegree ≤ n-1) (hd : Q.natDegree ≤ n) (hq : Regular Q)
    (hg : ∀ w : ℂ, ‖w‖ = 1 → ‖rat P Q w‖ ≤ 1) :
    1/(16*(n:ℝ)) ≤ n - 1/2 - (k+1/2:ℝ) * (coeff (rat P Q) k).re := by
  by_cases hc : (inside P).card = n-1
  · exact full_gap ⟨hn,hp,hd,hq,hg,hc⟩ hk
  have hh : (inside P).card ≤ n-1 :=
    (Multiset.card_le_card (Multiset.filter_le _ _)).trans ((card_roots' _).trans hp)
  have he : ((inside P).card:ℝ)+2 ≤ n := by exact_mod_cast (show (inside P).card+2 ≤ n by omega)
  have hl := coeff_bound (by omega : 0 < n) hp hd hq hg k
  have hr := mul_le_mul_of_nonneg_left (re_le_norm (coeff (rat P Q) k))
    (by positivity : 0 ≤ (k:ℝ)+1/2)
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1/(16*(n:ℝ)) ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; linarith
  linarith

theorem scalar_gap {P Q : ℂ[X]} {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k)
    (hp : P.natDegree ≤ n-1) (hd : Q.natDegree ≤ n) (hq : Regular Q)
    (hg : ∀ w : ℂ, ‖w‖ = 1 → ‖rat P Q w‖ ≤ 1) :
    1/(16*(n:ℝ)) ≤ n - 1/2 - (k+1/2:ℝ) * ‖coeff (rat P Q) k‖ := by
  obtain ⟨u,hu,he⟩ := phase_exists (coeff (rat P Q) k)
  have hs : rat (C u * P) Q = fun w => u * rat P Q w := by
    funext w
    simp [rat, mul_div_assoc]
  have hg' (w : ℂ) (hw : ‖w‖ = 1) : ‖rat (C u * P) Q w‖ ≤ 1 := by
    rw [hs,norm_mul,hu,one_mul]; exact hg w hw
  have hh := gap_re hn hk ((natDegree_C_mul_le u P).trans hp) hd hq hg'
  rwa [hs, coeff_scale, he] at hh

def delta (n : ℕ) := 8/3 * (1/(16*(n:ℝ)) - 1/(11*(2*(n:ℝ)-1)))

theorem delta_pos {n : ℕ} (hn : 2 ≤ n) : 0 < delta n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact mul_pos (by norm_num) (sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith)))

theorem scalar_arithmetic {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k) {c : ℝ}
    (hc : 1/(16*(n:ℝ)) ≤ n - 1/2 - (k+1/2:ℝ)*c) :
    c ≤ (Cstar n - delta n) / Cstar (k+1) := by
  have hN : n < k+1 := by omega
  obtain ⟨h1,h2⟩ := lambda_bound hn hN
  have hL := h1.trans h2
  have hd := delta_pos hn
  unfold delta at hd
  have hh : 1/(16*(n:ℝ)) - 1/(11*(2*(n:ℝ)-1)) ≤
      n - 1/2 - (k+1/2:ℝ)*c - LambdaStar n (k+1) := by linarith
  have hm := mul_le_mul (F_lower (hn.trans hN.le)) hh (by linarith) (F_pos (by omega : 1 ≤ k+1)).le
  have he : F (k+1) * (n - 1/2 - (k+1/2:ℝ)*c - LambdaStar n (k+1)) =
      Cstar n - c * Cstar (k+1) := by
    have hp := Cstar_pos (k+1)
    rw [F,LambdaStar, Nat.cast_add, Nat.cast_one, show (k:ℝ)+1-1/2 = k+1/2 by ring]
    field_simp
    ring
  rw [he] at hm
  rw [le_div_iff₀ (Cstar_pos _), delta]
  linarith

theorem proposition_4 {n : ℕ} (hn : 2 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ), n+1 ≤ N → ∀ P Q : ℂ[X],
      P.natDegree ≤ n-1 → Q.natDegree ≤ n → Regular Q →
      (∀ w : ℂ, ‖w‖ = 1 → ‖rat P Q w‖ ≤ 1) →
      ‖coeff (rat P Q) (N-1)‖ ≤ (Cstar n - δ) / Cstar N := by
  refine ⟨delta n, delta_pos hn, ?_⟩
  rintro (_|k) hN P Q hp hd hq hg
  · omega
  · exact scalar_arithmetic hn (by omega : n ≤ k) (scalar_gap hn (by omega) hp hd hq hg)
end Kreiss
