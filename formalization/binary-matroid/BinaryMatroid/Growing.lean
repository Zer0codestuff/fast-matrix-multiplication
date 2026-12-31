module

public import BinaryMatroid.ReedSolomon
public import BinaryMatroid.Family
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace BinaryMatroid.ReedSolomon
open Filter Topology Module

def size (h : ℕ) := h * 2^h * 2^h

lemma le_size (h : ℕ) : h ≤ size h := by
  unfold size
  exact (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity))

lemma bracket {n H : ℕ} (hH : 2 ≤ H) (hn : size H ≤ n) :
    ∃ h ≥ H, size h ≤ n ∧ n < 8*h*2^h*2^h := by
  let P := fun i => size i ≤ n
  let h := Nat.findGreatest P n
  have hh : H ≤ h := Nat.le_findGreatest ((le_size H).trans hn) (show P H from hn)
  have he : size h ≤ n := Nat.findGreatest_spec ((le_size H).trans hn) (show P H from hn)
  have hnext : n < size (h+1) := by
    by_contra! hle
    exact Nat.findGreatest_is_greatest (P := P) (show h < h+1 by omega)
      ((le_size _).trans hle) hle
  refine ⟨h,hh,he,hnext.trans_le ?_⟩
  rw [size,pow_succ]
  calc
    _ = (4*(h+1))*2^h*2^h := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

theorem levels {α₀ c₁ c₂ : ℝ} (ha : α₀ < 2)
    (pp : RankEstimate c₁ c₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ M : Family, ∀ᶠ n in atTop, ∃ h : ℕ, 2 ≤ h ∧ size h ≤ n ∧
      Certified (M n) α₀ c₁ c₂ h (8*h*2^h) := by
  classical
  have hd := delta_pos ha
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)
  obtain ⟨H,hH⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (half_pos hd)))
  let N := size (max H 2)
  have gen : ∀ n ≥ N, ∃ M : OnSize n, ∃ h : ℕ, 2 ≤ h ∧ size h ≤ n ∧
      Certified M α₀ c₁ c₂ h (8*h*2^h) := by
    intro n hn
    obtain ⟨h,hh,fit,close⟩ := bracket (le_max_right H 2) hn
    have hh' : 2 ≤ h := by omega
    let m : ℕ := 2^h
    have hm : 0 < m := by unfold m; positivity
    have big : (h:ℝ)+2 ≤ delta α₀*m := by
      have h₁ := hH h (by omega)
      simp only [pow_one] at h₁
      have h₂ := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^h)).mp h₁
      have h₃ : (2:ℝ) ≤ h := by exact_mod_cast hh'
      unfold m
      push_cast
      linarith
    obtain ⟨_,_,_,hc,hl,_,hj,hj'⟩ := parameters (g := 0) hd (min_le_left _ _)
      (by simp; positivity) big
    let F := GaloisField 2 h
    let := Fintype.ofFinite F
    have card : Nat.card F = m := GaloisField.card 2 h (by omega)
    let e : Fin m ≃ F := Fintype.equivOfCardEq (by rw [Fintype.card_fin,
      ← Nat.card_eq_fintype_card,card])
    let θ := finBasisOfFinrankEq Bit F (GaloisField.finrank 2 (by omega : h ≠ 0))
    let a := aPole (delta α₀) m
    let b := bPole (delta α₀) m
    have hk : b+b+(a-2*0+1) < m := by
      change a+b+1+b < m at hc
      omega
    obtain ⟨A,hw⟩ := witness e.injective hk
    obtain ⟨M,cert⟩ := certify A θ ha pp hc₁ hc₂ hm hh' hj hj' hw hl
      (n := n) (K := 8*h*2^h) (by rw [card]; exact fit) close
    exact ⟨M,h,hh',fit,cert⟩
  let M : Family := fun n => if hn : N ≤ n then (gen n hn).choose
    else ⟨Fin n,by simp,0,fun _ => 0⟩
  refine ⟨M,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  simp only [M,hn,↓reduceDIte]
  exact (gen n hn).choose_spec

end BinaryMatroid.ReedSolomon
