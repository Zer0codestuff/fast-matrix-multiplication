module

public import BinaryMatroid.Family
public import BinaryMatroid.Example
public import BinaryMatroid.Physical

/-! Exponential complexity on every sufficiently large ground size. -/
@[expose] public section
noncomputable section
namespace BinaryMatroid

/-- Absorb the constants, affine shift and PSD square in a fixed positive exponent. -/
theorem absorb {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ (κ : ℝ) (N : ℕ), 0 < κ ∧ ∀ n ≥ N, ∀ q : ℕ,
      c * Real.exp (a*n) ≤ b*((q:ℝ)+1)^2 → Real.exp (κ*n) ≤ q := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((4*b/c)/(a/4))
  refine ⟨a/4,N,by positivity,?_⟩
  intro n hn q hq
  let x := a/4*n
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : 4*b/c ≤ x := by
    have e := (div_lt_iff₀ (by positivity : 0 < a/4)).mp hN
    rw [mul_comm (N:ℝ)] at e
    exact e.le.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by positivity))
  have hg : 4*b ≤ c*Real.exp (2*x) := by
    rw [mul_comm c,← div_le_iff₀ hc]
    linarith [Real.add_one_le_exp (2*x)]
  have he : b*(2*Real.exp x)^2 ≤ b*((q:ℝ)+1)^2 := by
    calc
      _ = 4*b*(Real.exp x)^2 := by ring
      _ ≤ c*Real.exp (2*x)*(Real.exp x)^2 :=
        mul_le_mul_of_nonneg_right hg (sq_nonneg _)
      _ = c*Real.exp (a*n) := by
        rw [show a*n = 2*x+(x+x) by unfold x; ring,Real.exp_add,Real.exp_add]
        ring
      _ ≤ _ := hq
  have hs := le_of_mul_le_mul_left he hb
  have h1 := Real.one_le_exp hx
  change Real.exp x ≤ (q:ℝ)
  nlinarith [Nat.cast_nonneg (α := ℝ) q]

def Exponential (M : Family) (bases : Bool) (o : Objective) (κ : ℝ) (N : ℕ) :=
  ∀ n ≥ N, ∀ (kind : Kind) (q : ℕ),
    Formulates kind q (M n).cols bases o → Real.exp (κ*n) ≤ q

def ExactExponential (M : Family) (bases : Bool) (κ : ℝ) (N : ℕ) :=
  ∀ n ≥ N, ∀ (kind : Kind) (q : ℕ),
    Extension kind q (M n).cols bases → Real.exp (κ*n) ≤ q

theorem simultaneous {α₀ β c₁ c₂ : ℝ} {M : Family} {h K n₀ : ℕ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hh : 2 ≤ h) (hK : 0 < K)
    (cert : ∀ n ≥ n₀, Certified (M n) α₀ c₁ c₂ h K)
    (ha : α₀ < 2) (hb : 1 ≤ β) :
    ∃ (κ : ℝ) (N : ℕ), 0 < κ ∧ ∀ {bases o}, Objective.allowed α₀ β bases o →
      Exponential M bases o κ N := by
  have hp := epsilon_pos ha hb
  have he := exponent_pos hc₁ (delta_pos ha) hp (by omega : 0 < h)
  obtain ⟨κ,N,hκ,he'⟩ := absorb (div_pos he (by positivity : (0:ℝ) < K)) hc₂
    (by positivity : 0 < epsilon α₀ β / 2)
  refine ⟨κ,max n₀ N,hκ,?_⟩
  intro bases o ho n hn kind q hf
  exact he' n ((le_max_right _ _).trans hn) q
    ((cert n ((le_max_left _ _).trans hn)).2 β hb ho hf)

/-- Both polytopes and all requested approximation guarantees on the very same family.
The first exponent is uniform over the entire interval of maximum-weight factors. -/
theorem binary_matroid_exponential (gs : GarciaStichtenoth) (pp : PelleritiPokuttaThm31)
    (α₀ : ℝ) (ha₁ : 1 ≤ α₀) (ha : α₀ < 2) :
    ∃ (M : Family) (κ : ℝ) (N : ℕ), 0 < κ ∧
      (∀ bases : Bool, ExactExponential M bases κ N ∧
        ∀ α : ℝ, 1 ≤ α → α ≤ α₀ → Exponential M bases (.max α) κ N) ∧
      ∀ β : ℝ, 1 ≤ β → ∃ (κ' : ℝ) (N' T : ℕ), 0 < κ' ∧ 0 < T ∧
        Exponential M true (.min β 0 1) κ' N' ∧
        Exponential M true (.min β 1 T) κ' N' := by
  obtain ⟨c₁,c₂,hc₁,hc₂,hpp⟩ := pp.constants
  obtain ⟨h,K,n₀,M,hh,hK,cert⟩ := family_certificate gs ha hpp hc₁ hc₂
  obtain ⟨κ,N,hκ,hmax⟩ := simultaneous hc₁ hc₂ hh hK cert ha (le_refl 1)
  refine ⟨M,κ,N,hκ,?_,?_⟩
  · intro bases
    refine ⟨?_,fun α h₁ h₂ => hmax (o := .max α) ⟨h₁,h₂⟩⟩
    intro n hn kind q he
    exact hmax (bases := bases) (o := .max 1) ⟨le_rfl,ha₁⟩ n hn kind q
      (extension_formulates he)
  · intro β hb
    obtain ⟨κ',N',hκ',hmin⟩ := simultaneous hc₁ hc₂ hh hK cert ha hb
    obtain ⟨T,hT⟩ := exists_nat_gt (8*(β-1))
    have ht : 0 < T := by exact_mod_cast (show (0:ℝ) < T by linarith)
    exact ⟨κ',N',T,hκ',ht,hmin (o := .min β 0 1) ⟨rfl,rfl,by decide,by norm_num⟩,
      hmin (o := .min β 1 T) ⟨rfl,rfl,ht,by simpa using hT.le⟩⟩

end BinaryMatroid
