module

public import BinaryMatroid.Parameters
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
noncomputable section
namespace BinaryMatroid
open Module

/-- Labels are retained, including all loops. -/
structure OnSize (n : ℕ) where
  E : Type
  [finite : Finite E]
  card : Nat.card E = n
  r : ℕ
  cols : Representation E r

attribute [instance] OnSize.finite

def OnSize.matrix {n : ℕ} (M : OnSize n) : Matrix (Fin M.r) M.E Bit :=
  fun i j => M.cols j i

def Family := (n : ℕ) → OnSize n

/-- Quantitative certificate, common to all factors on the same matrix. -/
def Certified {n : ℕ} (M : OnSize n) (α₀ c₁ c₂ : ℝ) (h K : ℕ) : Prop :=
  M.matrix.rank = M.r ∧
  ∀ (β : ℝ), 1 ≤ β → ∀ {bases : Bool} {o : Objective}, Objective.allowed α₀ β bases o →
    ∀ {kind : Kind} {q : ℕ}, Formulates kind q M.cols bases o →
      epsilon α₀ β / 2 * Real.exp
        (exponent c₁ (delta α₀) (epsilon α₀ β) h / K * n) ≤ c₂*((q:ℝ)+1)^2

theorem certify {F : Type} [Field F] [Algebra Bit F] [Finite F] {m d h k K n : ℕ}
    (A : Defect F m d) (θ : Basis (Fin h) Bit F)
    {α₀ c₁ c₂ : ℝ} (ha : α₀ < 2)
    (pp : RankEstimate c₁ c₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hm : 0 < m) (hh : 2 ≤ h) (hj : h ≤ k/2) (hj' : delta α₀*m ≤ ((k/2 : ℕ):ℝ))
    (hw : ∀ s, KWise k (fun x : A.C => s+x.val))
    (hl : 1/2 - 17/4*delta α₀ ≤ (d : ℝ)/m)
    (fit : h*m*Nat.card F ≤ n) (close : n < K*m) :
    ∃ M : OnSize n, Certified M α₀ c₁ c₂ h K := by
  let p := n - h*m*Nat.card F
  have card : Nat.card (Padded F m h p) = n := by
    rw [Defect.ground_size]
    exact Nat.add_sub_of_le fit
  let M : OnSize n := ⟨Padded F m h p,card,h*m,A.rep θ p⟩
  refine ⟨M,?_,?_⟩
  · have hb := A.binary_basis θ p A.C.zero_mem
    have e : Submodule.span Bit (Set.range (A.rep θ p)) = ⊤ := by
      apply top_unique
      rw [← hb.2]
      exact Submodule.span_mono (Set.image_subset_range _ _)
    change finrank Bit (Submodule.span Bit (Set.range (A.rep θ p))) = h*m
    rw [e,finrank_top,finrank_fin_fun]
  · intro β hb bases o ho kind q hf
    have hd : delta α₀ ≤ 1/32 := min_le_left _ _
    have hd' : delta α₀ ≤ (2-α₀)/64 := min_le_right _ _
    have b := A.finite_bound θ pp hc₁ hc₂ hm hh hj hj' hw ha hb hd hd' hl ho (p := p) hf
    have he := epsilon_pos ha hb
    have hc := exponent_pos hc₁ (delta_pos ha) he (by omega : 0 < h)
    have hK : 0 < K := Nat.pos_of_ne_zero (by intro h0; simp [h0] at close)
    refine le_trans ?_ b
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (K:ℝ)), mul_assoc, mul_comm (m:ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast close.le) hc.le

/-- The levels give all requested sizes with a single field and a single loss K. -/
theorem family_certificate {α₀ c₁ c₂ : ℝ} (gs : GarciaStichtenoth) (ha : α₀ < 2)
    (pp : RankEstimate c₁ c₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ (h K n₀ : ℕ) (M : Family), 2 ≤ h ∧ 0 < K ∧
      ∀ n ≥ n₀, Certified (M n) α₀ c₁ c₂ h K := by
  classical
  have hd := delta_pos ha
  obtain ⟨t,ht,hr,hg⟩ := select_field hd
  let R := 2^t
  let h := 2*t
  let q := R^2
  let K := h*q*R
  have hh : 2 ≤ h := by unfold h; omega
  have hr' : 1 < R := hr
  have hq : 0 < q := by unfold q; positivity
  have hK : 0 < K := by unfold K; positivity
  have hθ : finrank Bit (Square t) = h := GaloisField.finrank 2 (by omega)
  let θ := finBasisOfFinrankEq Bit (Square t) hθ
  obtain ⟨L,hL⟩ := exists_nat_gt (((h:ℝ)+2)/delta α₀)
  let n₀ := max (ground R h q 0) (K*L)
  have gen : ∀ n : ℕ, n₀ ≤ n → ∃ M : OnSize n, Certified M α₀ c₁ c₂ h K := by
    intro n hn
    obtain ⟨e,fit,close⟩ := tower_bracket hr' (by omega : 0 < h) hq
      (le_trans (le_max_left _ _) hn)
    let m := towerLength R e
    have hn' : n < K*m := by
      have eq : K*m = ground R h q e * R := by unfold K ground m; ring
      rw [eq]
      exact close
    have hL' := Nat.lt_of_mul_lt_mul_left
      (lt_of_le_of_lt (show K*L ≤ n from (le_max_right _ _).trans hn) hn')
    have hm : 0 < m := by omega
    have big : (h:ℝ)+2 ≤ delta α₀*m := by
      rw [mul_comm,← div_le_iff₀ hd]
      exact hL.le.trans (by exact_mod_cast hL'.le)
    obtain ⟨g,hg',⟨P⟩⟩ := gs.level t ht e
    have small : (g:ℝ) < delta α₀*m/4 := by
      change (g:ℝ) < (m:ℝ)/((2:ℝ)^t-1) at hg'
      have e' := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) m)
      rw [← mul_div_assoc,mul_one,← mul_div_assoc,mul_comm _ (delta α₀)] at e'
      exact hg'.trans_le e'
    obtain ⟨ha',hb',_,hc,hl,_,hj,hj'⟩ := parameters hd (min_le_left _ _) small big
    obtain ⟨A,_,_,_,_,hw⟩ := P.compile ha' hb' hc
    exact certify A θ ha pp hc₁ hc₂ hm hh hj hj' hw hl
      (by rw [square_card ht]; exact fit) hn'
  let M : Family := fun n => if hn : n₀ ≤ n then (gen n hn).choose
    else ⟨Fin n,by simp,0,fun _ => 0⟩
  refine ⟨h,K,n₀,M,hh,hK,fun n hn => ?_⟩
  simp only [M,hn,↓reduceDIte]
  exact (gen n hn).choose_spec

end BinaryMatroid
