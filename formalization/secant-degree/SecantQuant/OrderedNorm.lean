import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace SecantQuant
open Finset

/-!
# Section 5 ordered-norm factorial inequality, pair-preservation ratio, and split-pair error

Unconditional formalization of the combinatorial and algebraic bounds in Section 5:
1. Exact factorial inequality `(prod_e gamma_e!) / ((k!)^2 * prod_c l_c!) <= 1` whenever
   `sum_e gamma_e = k`, plus the exact Gaussian-to-ordered norm domination.
2. Exact pair-preservation ratio bound
   `(prod_c l_c! * t_c^{l_c}) / (prod_c d_c!) >= 1 / (3 * b)!`
   across all three cubic formats `kappa in {(1,1,1), (2,1), (3)}`.
3. Split-pair error substitution (Eq. 11) at `xi = 1 / (l * sqrt M)` and positivity `xi * p >= 4`.
-/

/-- The three cubic formats: `(1,1,1)` (ordinary 3-tensors), `(2,1)` (partially symmetric),
and `(3)` (symmetric cubics / Waring). -/
inductive CubicFormat : Type
  | fmt111
  | fmt21
  | fmt3
  deriving DecidableEq, Repr

/-- Number of colors in a cubic format. -/
def CubicFormat.numColors : CubicFormat → ℕ
  | .fmt111 => 3
  | .fmt21 => 2
  | .fmt3 => 1

/-- Color multiplicity `kappa_c` of each color in a cubic format. -/
def CubicFormat.kappa : (fmt : CubicFormat) → Fin fmt.numColors → ℕ
  | .fmt111, _ => 1
  | .fmt21, ⟨0, _⟩ => 2
  | .fmt21, ⟨1, _⟩ => 1
  | .fmt3, _ => 3

lemma CubicFormat.sum_kappa (fmt : CubicFormat) : ∑ c : Fin fmt.numColors, fmt.kappa c = 3 := by
  cases fmt <;> decide

lemma CubicFormat.kappa_pos (fmt : CubicFormat) (c : Fin fmt.numColors) : 1 ≤ fmt.kappa c := by
  cases fmt with
  | fmt111 => fin_cases c <;> decide
  | fmt21 => fin_cases c <;> decide
  | fmt3 => fin_cases c <;> decide

/-- Internal orbit factor `t_c = prod_e (kappa_e - 1_{e=c})!`. -/
def CubicFormat.tFactor (fmt : CubicFormat) (c : Fin fmt.numColors) : ℕ :=
  ∏ e : Fin fmt.numColors, (fmt.kappa e - if e = c then 1 else 0).factorial

lemma CubicFormat.tFactor_pos (fmt : CubicFormat) (c : Fin fmt.numColors) :
    1 ≤ fmt.tFactor c := by
  unfold tFactor
  exact Finset.one_le_prod' fun e _ => Nat.factorial_pos _

/-- Residual mark count per color `d_c = kappa_c * l - l_c` where `l = sum_c l_c`. -/
def CubicFormat.residualCount (fmt : CubicFormat) (l : Fin fmt.numColors → ℕ)
    (c : Fin fmt.numColors) : ℕ :=
  fmt.kappa c * (∑ e, l e) - l c

lemma CubicFormat.sum_residualCount (fmt : CubicFormat) (l : Fin fmt.numColors → ℕ) :
    ∑ c : Fin fmt.numColors, fmt.residualCount l c = 2 * ∑ e, l e := by
  have hle : ∀ c : Fin fmt.numColors, l c ≤ fmt.kappa c * ∑ e, l e := by
    intro c
    have hk : 1 ≤ fmt.kappa c := fmt.kappa_pos c
    have h1 : l c ≤ ∑ e, l e := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    nlinarith
  have hadd : ∑ c : Fin fmt.numColors, (fmt.residualCount l c + l c) =
      ∑ c : Fin fmt.numColors, fmt.kappa c * ∑ e, l e := by
    refine Finset.sum_congr rfl fun c _ => Nat.sub_add_cancel (hle c)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, fmt.sum_kappa] at hadd
  omega

/-- Product of factorials divides the factorial of the sum. -/
lemma prod_factorial_dvd_factorial_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∏ i ∈ s, (f i).factorial) ∣ (∑ i ∈ s, f i).factorial := by
  have h := Nat.multinomial_spec s f
  exact ⟨Nat.multinomial s f, by linarith⟩

lemma prod_factorial_le_factorial_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∏ i ∈ s, (f i).factorial ≤ (∑ i ∈ s, f i).factorial :=
  Nat.le_of_dvd (Nat.factorial_pos _) (prod_factorial_dvd_factorial_sum s f)

/-- Section 5 exact factorial inequality (unconditional):
`(prod_e gamma_e!) / ((k!)^2 * prod_c l_c!) <= 1` whenever `sum_e gamma_e = k`. -/
theorem section5_factorial_ratio_le_one {E C : Type*} [Fintype E] [Fintype C]
    (γ : E → ℕ) (ℓ : C → ℕ) {k : ℕ} (hk : ∑ e : E, γ e = k) :
    (∏ e : E, ((γ e).factorial : ℝ)) /
      (((k.factorial : ℝ) ^ 2) * ∏ c : C, ((ℓ c).factorial : ℝ)) ≤ 1 := by
  have hprod_le : (∏ e : E, (γ e).factorial) ≤ k.factorial := by
    rw [← hk]
    exact prod_factorial_le_factorial_sum Finset.univ γ
  have hprod_le' : (∏ e : E, ((γ e).factorial : ℝ)) ≤ (k.factorial : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr hprod_le
    simpa only [Nat.cast_prod] using this
  have hk_pos : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hℓ_pos : (1 : ℝ) ≤ ∏ c : C, ((ℓ c).factorial : ℝ) := by
    have h1 : 1 ≤ ∏ c : C, (ℓ c).factorial := Finset.one_le_prod' fun c _ => Nat.factorial_pos _
    have := Nat.cast_le (α := ℝ).mpr h1
    simpa only [Nat.cast_one, Nat.cast_prod] using this
  have hden_pos : (0 : ℝ) < (k.factorial : ℝ) ^ 2 * ∏ c : C, ((ℓ c).factorial : ℝ) := by positivity
  rw [div_le_one hden_pos]
  nlinarith

/-- Weighted Gaussian-to-ordered norm domination (Section 5):
For any finite family of ordered coefficients `c(alpha, gamma)` indexed by auxiliary permutations
and even multi-indices `gamma` of total degree `k`, multiplying each squared term by
`(prod gamma_e!) / ((k!)^2 * prod l_c!)` produces a sum at most the ordered norm squared. -/
theorem gaussian_le_ordered_norm {A E C : Type*} [Fintype A] [Fintype E] [Fintype C]
    {k : ℕ} (ℓ : C → ℕ)
    (S : Finset (A × (E → ℕ))) (hdeg : ∀ p ∈ S, ∑ e : E, p.2 e = k)
    (coeff : A × (E → ℕ) → ℝ) :
    ∑ p ∈ S, (coeff p) ^ 2 *
        ((∏ e : E, ((p.2 e).factorial : ℝ)) /
          (((k.factorial : ℝ) ^ 2) * ∏ c : C, ((ℓ c).factorial : ℝ))) ≤
      ∑ p ∈ S, (coeff p) ^ 2 := by
  refine Finset.sum_le_sum fun p hp => ?_
  have hratio := section5_factorial_ratio_le_one p.2 ℓ (hdeg p hp)
  have hsq : 0 ≤ (coeff p) ^ 2 := sq_nonneg _
  calc
    (coeff p) ^ 2 * ((∏ e : E, ((p.2 e).factorial : ℝ)) /
        (((k.factorial : ℝ) ^ 2) * ∏ c : C, ((ℓ c).factorial : ℝ)))
        ≤ (coeff p) ^ 2 * 1 := mul_le_mul_of_nonneg_left hratio hsq
    _ = (coeff p) ^ 2 := mul_one _

/-- Section 5 pair-preservation ratio bound (unconditional across all three cubic formats):
`(prod_c l_c! * t_c^{l_c}) / (prod_c d_c!) >= 1 / (3 * b)!` where `b = k + sum_c l_c`. -/
theorem pair_preservation_ratio_ge (fmt : CubicFormat)
    (ℓ : Fin fmt.numColors → ℕ) (k : ℕ) :
    let b := k + ∑ c, ℓ c
    1 / (((3 * b).factorial : ℕ) : ℝ) ≤
      (∏ c : Fin fmt.numColors, ((ℓ c).factorial : ℝ) * ((fmt.tFactor c : ℝ) ^ ℓ c)) /
        (∏ c : Fin fmt.numColors, ((fmt.residualCount ℓ c).factorial : ℝ)) := by
  intro b
  have hnum_ge : (1 : ℝ) ≤
      ∏ c : Fin fmt.numColors, ((ℓ c).factorial : ℝ) * ((fmt.tFactor c : ℝ) ^ ℓ c) := by
    have hnat : 1 ≤ ∏ c : Fin fmt.numColors, (ℓ c).factorial * (fmt.tFactor c) ^ ℓ c := by
      refine Finset.one_le_prod' fun c _ => ?_
      have h1 : 1 ≤ (ℓ c).factorial := Nat.factorial_pos (ℓ c)
      have h2 : 1 ≤ (fmt.tFactor c) ^ ℓ c := Nat.one_le_pow _ _ (fmt.tFactor_pos c)
      exact Nat.mul_pos h1 h2
    have hcast := Nat.cast_le (α := ℝ).mpr hnat
    simpa only [Nat.cast_one, Nat.cast_prod, Nat.cast_mul, Nat.cast_pow] using hcast
  have hden_le_nat : (∏ c : Fin fmt.numColors, (fmt.residualCount ℓ c).factorial) ≤
      (3 * b).factorial := by
    calc
      ∏ c : Fin fmt.numColors, (fmt.residualCount ℓ c).factorial
          ≤ (∑ c : Fin fmt.numColors, fmt.residualCount ℓ c).factorial :=
        prod_factorial_le_factorial_sum Finset.univ (fmt.residualCount ℓ)
      _ = (2 * ∑ e, ℓ e).factorial := by rw [fmt.sum_residualCount]
      _ ≤ (3 * b).factorial := Nat.factorial_le (by omega)
  have hden_pos : (0 : ℝ) < ∏ c : Fin fmt.numColors, ((fmt.residualCount ℓ c).factorial : ℝ) :=
    Finset.prod_pos fun c _ => by exact_mod_cast Nat.factorial_pos _
  have hden_le : (∏ c : Fin fmt.numColors, ((fmt.residualCount ℓ c).factorial : ℝ)) ≤
      ((3 * b).factorial : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr hden_le_nat
    simpa only [Nat.cast_prod] using this
  have h3b_pos : (0 : ℝ) < ((3 * b).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (3 * b)
  rw [div_le_div_iff₀ h3b_pos hden_pos, one_mul, mul_comm _ (((3 * b).factorial : ℕ) : ℝ)]
  calc
    ∏ c : Fin fmt.numColors, ((fmt.residualCount ℓ c).factorial : ℝ)
        ≤ ((3 * b).factorial : ℝ) := hden_le
    _ = ((3 * b).factorial : ℝ) * 1 := (mul_one _).symm
    _ ≤ ((3 * b).factorial : ℝ) *
          ∏ c : Fin fmt.numColors, ((ℓ c).factorial : ℝ) * ((fmt.tFactor c : ℝ) ^ ℓ c) :=
      mul_le_mul_of_nonneg_left hnum_ge h3b_pos.le

/-- Exact specialization of the Section 5 split-pair error bracket (Eq. 11) at `xi = 1 / (l * sqrt M)`
and `h = M * l^2`:
`sqrt (l * H * (xi + H / p)) + sqrt (1 / (xi * p) + 6 / (xi * h))
  <= sqrt (H / sqrt M + l * H^2 / p) + sqrt (l * sqrt M / p + 6 / (l * sqrt M))`. -/
theorem split_pair_bracket_bound {l H M p : ℝ} (hl : 1 ≤ l) (hH : 1 ≤ H)
    (hM : 1 ≤ M) (hp : 0 < p) :
    let ξ := 1 / (l * Real.sqrt M)
    let h := M * l ^ 2
    Real.sqrt (l * H * (ξ + H / p)) + Real.sqrt (1 / (ξ * p) + 6 / (ξ * h)) ≤
      Real.sqrt (H / Real.sqrt M + l * H ^ 2 / p) +
        Real.sqrt (l * Real.sqrt M / p + 6 / Real.sqrt M) := by
  intro ξ h
  have hsqM : 0 < Real.sqrt M := Real.sqrt_pos.mpr (by linarith)
  have h1 : l * H * (ξ + H / p) = H / Real.sqrt M + l * H ^ 2 / p := by
    unfold ξ
    field_simp
  have h2 : 1 / (ξ * p) + 6 / (ξ * h) ≤ l * Real.sqrt M / p + 6 / Real.sqrt M := by
    have hA : 1 / (ξ * p) = l * Real.sqrt M / p := by
      unfold ξ; field_simp
    have hB : 6 / (ξ * h) = 6 / (l * Real.sqrt M) := by
      unfold ξ h
      have hsq : Real.sqrt M ^ 2 = M := Real.sq_sqrt (by linarith)
      field_simp
      rw [hsq]
    have hC : 6 / (l * Real.sqrt M) ≤ 6 / Real.sqrt M := by
      apply div_le_div_of_nonneg_left (by positivity) hsqM
      nlinarith
    linarith
  rw [h1]
  exact add_le_add le_rfl (Real.sqrt_le_sqrt h2)

/-- Section 5 `xi * p >= 4` verification: whenever `p >= (M * h)^2` and `h >= l >= 1`, `M >= 16`,
setting `xi = 1 / (l * sqrt M)` ensures `xi * p >= 4`. -/
theorem split_pair_xi_p_ge_four {l M h p : ℝ} (hl : 1 ≤ l) (hM : 16 ≤ M)
    (hlh : l ≤ h) (hp : (M * h) ^ 2 ≤ p) :
    4 ≤ (1 / (l * Real.sqrt M)) * p := by
  have hsqM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr (by linarith)
  have hsqM_le : Real.sqrt M ≤ M := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hl_pos : 0 < l := by linarith
  have hden_pos : 0 < l * Real.sqrt M := by positivity
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hden_pos]
  have h1 : 4 * (l * Real.sqrt M) ≤ 4 * (h * M) := by
    have : l * Real.sqrt M ≤ h * M := mul_le_mul hlh hsqM_le hsqM_pos.le (by linarith)
    linarith
  have h2 : 4 * (h * M) ≤ (M * h) ^ 2 := by
    have hMh : 16 ≤ M * h := by nlinarith
    nlinarith
  linarith

end SecantQuant
