module

public import BinaryMatroid.Family
public import BinaryMatroid.Example
public import BinaryMatroid.Physical
public import BinaryMatroid.Tower
public import BinaryMatroid.Obstruction
public import BinaryMatroid.Analytic
public import BinaryMatroid.Rate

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

open Filter

def FormulationBound (r : ℕ → ℝ) (M : Family) (bases : Bool) (o : Objective)
    (κ : ℝ) (N : ℕ) :=
  ∀ n ≥ N, ∀ (kind : Kind) (q : ℕ),
    Formulates kind q (M n).cols bases o → Real.exp (κ*r n) ≤ q

def ExtensionBound (r : ℕ → ℝ) (M : Family) (bases : Bool) (κ : ℝ) (N : ℕ) :=
  ∀ n ≥ N, ∀ (kind : Kind) (q : ℕ),
    Extension kind q (M n).cols bases → Real.exp (κ*r n) ≤ q

theorem bundle {α₀ : ℝ} (ha₁ : 1 ≤ α₀) (r : ℕ → ℝ) (M : Family)
    (all : ∀ β : ℝ, 1 ≤ β → ∃ (κ : ℝ) (N : ℕ), 0 < κ ∧ ∀ {bases o},
      Objective.allowed α₀ β bases o → FormulationBound r M bases o κ N) :
    ∃ (M : Family) (κ : ℝ) (N : ℕ), 0 < κ ∧
      (∀ bases : Bool, ExtensionBound r M bases κ N ∧
        ∀ α : ℝ, 1 ≤ α → α ≤ α₀ → FormulationBound r M bases (.max α) κ N) ∧
      ∀ β : ℝ, 1 ≤ β → ∃ (κ' : ℝ) (N' T : ℕ), 0 < κ' ∧ 0 < T ∧
        FormulationBound r M true (.min β 0 1) κ' N' ∧
        FormulationBound r M true (.min β 1 T) κ' N' := by
  obtain ⟨κ,N,hκ,hmax⟩ := all 1 le_rfl
  refine ⟨M,κ,N,hκ,?_,?_⟩
  · intro bases
    refine ⟨?_,fun α h₁ h₂ => hmax (o := .max α) ⟨h₁,h₂⟩⟩
    intro n hn kind q he
    exact hmax (bases := bases) (o := .max 1) ⟨le_rfl,ha₁⟩ n hn kind q
      (extension_formulates he)
  · intro β hb
    obtain ⟨κ',N',hκ',hmin⟩ := all β hb
    obtain ⟨T,hT⟩ := exists_nat_gt (8*(β-1))
    have ht : 0 < T := by exact_mod_cast (show (0:ℝ) < T by linarith)
    exact ⟨κ',N',T,hκ',ht,hmin (o := .min β 0 1) ⟨rfl,rfl,by decide,by norm_num⟩,
      hmin (o := .min β 1 T) ⟨rfl,rfl,ht,by simpa using hT.le⟩⟩

/-- Full exponential conclusion from codes with good Schur squares. -/
theorem binary_matroid_exponential_of_squares (α₀ : ℝ) (ha₁ : 1 ≤ α₀) (ha : α₀ < 2)
    (codes : SchurSupply (delta α₀)) :
    ∃ (M : Family) (κ : ℝ) (N : ℕ), 0 < κ ∧
      (∀ bases : Bool, ExactExponential M bases κ N ∧
        ∀ α : ℝ, 1 ≤ α → α ≤ α₀ → Exponential M bases (.max α) κ N) ∧
      ∀ β : ℝ, 1 ≤ β → ∃ (κ' : ℝ) (N' T : ℕ), 0 < κ' ∧ 0 < T ∧
        Exponential M true (.min β 0 1) κ' N' ∧
        Exponential M true (.min β 1 T) κ' N' := by
  obtain ⟨c₁,c₂,hc₁,hc₂,hpp⟩ := pelleritiPokutta.constants
  obtain ⟨h,K,n₀,M,hh,hK,cert⟩ := certificate_of_squares ha codes hpp hc₁ hc₂
  exact bundle ha₁ (fun n => n) M (fun _ hb => simultaneous hc₁ hc₂ hh hK cert ha hb)

/-- The same family works for both kinds of lift, both polytopes and all
the indicated approximation factors. There is no external input. -/
theorem binary_matroid_exponential (α₀ : ℝ) (ha₁ : 1 ≤ α₀) (ha : α₀ < 2) :
    ∃ (M : Family) (κ : ℝ) (N : ℕ), 0 < κ ∧
      (∀ bases : Bool, ExactExponential M bases κ N ∧
        ∀ α : ℝ, 1 ≤ α → α ≤ α₀ → Exponential M bases (.max α) κ N) ∧
      ∀ β : ℝ, 1 ≤ β → ∃ (κ' : ℝ) (N' T : ℕ), 0 < κ' ∧ 0 < T ∧
        Exponential M true (.min β 0 1) κ' N' ∧
        Exponential M true (.min β 1 T) κ' N' := by
  exact binary_matroid_exponential_of_squares α₀ ha₁ ha
    (schur_supply (delta_pos ha) (min_le_left _ _))

/-- Exact lifts of both polytopes, with no parameters or hypotheses. -/
theorem binary_matroid_exact :
    ∃ (M : Family) (κ : ℝ) (N : ℕ), 0 < κ ∧ ∀ bases : Bool,
      ∀ n ≥ N, ∀ (kind : Kind) (q : ℕ),
        Extension kind q (M n).cols bases → Real.exp (κ*n) ≤ q := by
  obtain ⟨M,κ,N,hκ,he,_⟩ := binary_matroid_exponential 1 le_rfl (by norm_num)
  exact ⟨M,κ,N,hκ,fun bases => (he bases).1⟩

/-- No curve or analytic hypotheses. The exponent is κ √n / (log n)². -/
theorem binary_matroid_reed_solomon (α₀ : ℝ) (ha₁ : 1 ≤ α₀) (ha : α₀ < 2) :
    ∃ (M : Family) (κ : ℝ) (N : ℕ), 0 < κ ∧
      (∀ bases : Bool, ExtensionBound ReedSolomon.rate M bases κ N ∧
        ∀ α : ℝ, 1 ≤ α → α ≤ α₀ → FormulationBound ReedSolomon.rate M bases (.max α) κ N) ∧
      ∀ β : ℝ, 1 ≤ β → ∃ (κ' : ℝ) (N' T : ℕ), 0 < κ' ∧ 0 < T ∧
        FormulationBound ReedSolomon.rate M true (.min β 0 1) κ' N' ∧
        FormulationBound ReedSolomon.rate M true (.min β 1 T) κ' N' := by
  obtain ⟨c₁,c₂,hc₁,hc₂,hpp⟩ := pelleritiPokutta.constants
  obtain ⟨M,levels⟩ := ReedSolomon.levels ha hpp hc₁ hc₂
  apply bundle ha₁ ReedSolomon.rate M
  intro β hb
  have he := epsilon_pos ha hb
  have hd := delta_pos ha
  have hc := ReedSolomon.constant_pos hc₁ hd he
  obtain ⟨κ,L,hκ,habs⟩ := absorb hc hc₂ (by positivity : 0 < epsilon α₀ β / 2)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (levels.and (ReedSolomon.rate_large.eventually_ge_atTop ((L:ℝ)+2)))
  refine ⟨κ/2,N,by positivity,?_⟩
  intro bases o ho n hn kind q hf
  obtain ⟨⟨h,hh,fit,cert⟩,hl⟩ := hN n hn
  let j := ⌊ReedSolomon.rate n⌋₊
  have hj : L ≤ j := Nat.le_floor (by linarith)
  have hlo : ReedSolomon.rate n < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have jle : (j:ℝ) ≤ ReedSolomon.rate n := Nat.floor_le (by linarith)
  have e : κ/2 * ReedSolomon.rate n ≤ κ*j := by
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hκ.le
  refine (Real.exp_le_exp.mpr e).trans (habs j hj q ?_)
  refine le_trans ?_ (cert.2 β hb ho hf)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left jle hc.le).trans
    (ReedSolomon.compare hc₁ hd he hh fit))

end BinaryMatroid
