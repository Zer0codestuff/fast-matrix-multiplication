module

public import BinaryMatroid.SquareCode
public import BinaryMatroid.Family

@[expose] public section
noncomputable section
namespace BinaryMatroid
open Module

/-- Only one code over a fixed field is needed at each scale. The support
condition applies to the whole span of products, including cancellations. -/
def SchurSupply (δ : ℝ) : Prop :=
  ∃ h B L : ℕ, 2 ≤ h ∧ 0 < B ∧ ∀ l ≥ L, ∃ m k : ℕ,
    m ≤ l ∧ l < B*m ∧ δ*m ≤ ((k/2 : ℕ) : ℝ) ∧
    ∃ D : Submodule (GaloisField 2 h) (Word (GaloisField 2 h) m),
      1/2 - 17/4*δ ≤ (finrank (GaloisField 2 h) D : ℝ)/m ∧
      SquareCode.Far (SquareCode.square D) k

theorem certificate_of_squares {α₀ c₁ c₂ : ℝ} (ha : α₀ < 2)
    (codes : SchurSupply (delta α₀))
    (pp : RankEstimate c₁ c₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ (h K n₀ : ℕ) (M : Family), 2 ≤ h ∧ 0 < K ∧
      ∀ n ≥ n₀, Certified (M n) α₀ c₁ c₂ h K := by
  classical
  obtain ⟨h,B,L,hh,hB,H⟩ := codes
  let F := GaloisField 2 h
  let θ := finBasisOfFinrankEq Bit F (GaloisField.finrank 2 (by omega : h ≠ 0))
  let a := h * Nat.card F
  have ha' : 0 < a := Nat.mul_pos (by omega) Nat.card_pos
  let K := B*a
  have hK : 0 < K := Nat.mul_pos hB ha'
  have hd := delta_pos ha
  obtain ⟨T,hT⟩ := exists_nat_gt ((h:ℝ)/delta α₀)
  let n₀ := max (L*a) (K*T)
  have gen : ∀ n ≥ n₀, ∃ M : OnSize n, Certified M α₀ c₁ c₂ h K := by
    intro n hn
    obtain ⟨m,k,hfit,hclose,hk,D,hr,hfar⟩ :=
      H (n/a) ((Nat.le_div_iff_mul_le ha').mpr ((le_max_left _ _).trans hn))
    have fit : h*m*Nat.card F ≤ n := by
      rw [mul_right_comm]
      exact (Nat.le_div_iff_mul_le ha').mp hfit |>.trans' (le_of_eq (Nat.mul_comm _ _))
    have close : n < K*m := by
      rw [show K*m = B*m*a by unfold K; ring]
      exact (Nat.div_lt_iff_lt_mul ha').mp hclose
    have big : T < m := Nat.lt_of_mul_lt_mul_left
      (lt_of_le_of_lt (show K*T ≤ n from (le_max_right _ _).trans hn) close)
    have hj : h ≤ k/2 := by
      have hle : (h:ℝ)/delta α₀ ≤ m := hT.le.trans (by exact_mod_cast big.le)
      rw [div_le_iff₀ hd,mul_comm] at hle
      exact_mod_cast hle.trans hk
    obtain ⟨A,_,_,_,hw⟩ := SquareCode.compile D hfar
    exact certify A θ ha pp hc₁ hc₂ (by omega) hh hj hk hw hr fit close
  let M : Family := fun n => if hn : n₀ ≤ n then (gen n hn).choose
    else ⟨Fin n,by simp,0,fun _ => 0⟩
  refine ⟨h,K,n₀,M,hh,hK,fun n hn => ?_⟩
  simp only [M,hn,↓reduceDIte]
  exact (gen n hn).choose_spec

end BinaryMatroid
