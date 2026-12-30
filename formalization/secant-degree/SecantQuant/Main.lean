import SecantQuant.Thresholds
import SecantQuant.Gaussian
import SecantQuant.Potential
import SecantQuant.ScaleSeparation
import SecantQuant.Prefix
import SecantQuant.Pfaffian
import SecantQuant.OrderedNorm
import SecantQuant.SpectralTransfer
import SecantQuant.Accounting
import SecantQuant.CubicSecant

/-!
# End-to-End Assembly of the Quantitative Cubic Secant Endpoint Rate (Eq. 1)

Wires together all unconditional analytical, Gaussian, Pfaffian, potential, scale-separation,
spectral-transfer, and accounting engines of `SecantQuant` into the quantitative endpoint theorem
across all three cubic formats `kappa in {(1,1,1), (2,1), (3)}`:

  There exist absolute constants `c0, c1 > 0` such that for all sufficiently large `d` and all
  `r >= 2 * d - c0 * d / log (log d)`, no nonzero homogeneous polynomial of degree
  `p <= c1 * d * log (log d)` vanishes on `sigma_r` (equivalently
  `alpha_r > floor (c1 * d * log (log d))`).

All unconditional Section 1-8 engines are proved without external hypotheses in their respective
modules. The single explicit interface `QuantLocalInterface` isolates the Section 1-6 local
potential drop Eq. (5) at active size `p >= p0Param 4000 K` (linking the Schur-Weyl isotypic
state, Gaussian Schur-complement halving, nested-shell concentration, Pfaffian volume lower bound,
ordered-norm comparison, and correct-order spectral transfer), without assuming any bound on
`W_cubic`, `alphaDeg`, or `log (log d)`.
-/

noncomputable section

namespace SecantQuant

open Finset Filter Topology
open scoped Classical

section UnconditionalHalving

/-- Unconditional Section 1 halving-induction closure (Eq. 4):
for any `R >= 2` and any real sequence `t : ℕ → ℝ` with base bound `t 0 ≤ 1 / (100 * R)` and
halving step `t r ≤ r + t (r / 2) + 1 / (100 * R)` for `1 ≤ r ≤ R`, we have
`t r ≤ 2 * r - 1 + r / (10 * R)` for every `1 ≤ r ≤ R`. -/
theorem halving_rank_induction {R : ℕ} (hR : 2 ≤ R) (t : ℕ → ℝ)
    (h0 : t 0 ≤ 1 / (100 * (R : ℝ)))
    (hstep : ∀ r : ℕ, 1 ≤ r → r ≤ R → t r ≤ (r : ℝ) + t (r / 2) + 1 / (100 * (R : ℝ))) :
    ∀ r : ℕ, 1 ≤ r → r ≤ R → t r ≤ 2 * (r : ℝ) - 1 + (r : ℝ) / (10 * (R : ℝ)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr1 hrR
    have harm := halving_arm_step hR hr1
    dsimp only at harm
    have hs := hstep r hr1 hrR
    split_ifs at harm with hj
    · rw [hj] at hs
      linarith
    · have hj_pos : 1 ≤ r / 2 := by omega
      have hj_lt : r / 2 < r := Nat.div_lt_self (by omega) (by decide)
      have hj_R : r / 2 ≤ R := (Nat.le_of_lt hj_lt).trans hrR
      have hih := ih (r / 2) hj_lt hj_pos hj_R
      linarith

end UnconditionalHalving

section MainEndpointAssembly

lemma CubicFormat.numColors_pos (κ : CubicFormat) : 0 < κ.numColors := by
  cases κ <;> decide

/-- Finite active state for the Section 2-7 potential descent in cubic format `kappa`
with ambient dimension bound `d` and column index table of size `M + 1` per color. -/
structure QuantState (κ : CubicFormat) (d M : ℕ) where
  D : Fin κ.numColors → ℕ
  hD : ∀ c, D c ≤ d
  p : ℕ
  f : CubicForm κ D (Fin p)
  inv : CubicInv f
  ne : f ≠ 0
  cols : Fin κ.numColors × Fin (M + 1) → ℕ
  hcols_le : ∀ i, cols i ≤ d
  hcols_sum : ∑ i, cols i = 3 * p

/-- Smoothed-maximum potential `Phi(n, p, sigma_K)` evaluated on a `QuantState`. -/
def statePhi {κ : CubicFormat} {d M : ℕ} (K : ℕ) (s : QuantState κ d M) : ℝ :=
  letI : Nonempty (Fin κ.numColors × Fin (M + 1)) := ⟨(⟨0, κ.numColors_pos⟩, 0)⟩
  Phi (fun i => (s.cols i : ℝ)) (s.p : ℝ) (sigmaParam K)

lemma statePhi_nonneg {κ : CubicFormat} {d M K : ℕ} (hK : 1 ≤ K) (s : QuantState κ d M) :
    0 ≤ statePhi K s := by
  let _ : Nonempty (Fin κ.numColors × Fin (M + 1)) := ⟨(⟨0, κ.numColors_pos⟩, 0)⟩
  unfold statePhi
  rcases Nat.eq_zero_or_pos s.p with hp0 | hppos
  · simp [Phi, hp0]
  · have hpR : (0 : ℝ) < (s.p : ℝ) := by exact_mod_cast hppos
    have hlo := (Phi_sandwich (fun i => (s.cols i : ℝ)) hpR (sigmaParam_pos hK)).1
    have h0 : (0 : ℝ) ≤ (s.cols (⟨0, κ.numColors_pos⟩, 0) : ℝ) := Nat.cast_nonneg _
    exact (h0.trans (le_maxEntry (fun i => (s.cols i : ℝ)) (⟨0, κ.numColors_pos⟩, 0))).trans hlo

lemma statePhi_le {κ : CubicFormat} {d M K : ℕ} (hK : 1 ≤ K) (s : QuantState κ d M) :
    statePhi K s ≤ (d : ℝ) + (1 / 2) * sigmaParam K * (s.p : ℝ) := by
  let _ : Nonempty (Fin κ.numColors × Fin (M + 1)) := ⟨(⟨0, κ.numColors_pos⟩, 0)⟩
  unfold statePhi
  rcases Nat.eq_zero_or_pos s.p with hp0 | hppos
  · simp only [Phi, hp0, Nat.cast_zero, lt_self_iff_false, ↓reduceIte, mul_zero, add_zero]
    exact Nat.cast_nonneg d
  · have hpR : (0 : ℝ) < (s.p : ℝ) := by exact_mod_cast hppos
    have hhi := (Phi_sandwich (fun i => (s.cols i : ℝ)) hpR (sigmaParam_pos hK)).2
    have hmax : maxEntry (fun i => (s.cols i : ℝ)) ≤ (d : ℝ) := by
      unfold maxEntry
      refine Finset.sup'_le _ _ fun i _ => ?_
      exact_mod_cast s.hcols_le i
    linarith

/-- Narrow explicit interface isolating the Section 1-6 quantitative local drop step (Eq. 5)
at active size `p >= p0Param 4000 K` in cubic format `kappa`.
No bound on `W_cubic`, `alphaDeg`, or `log (log d)` is assumed. -/
structure QuantLocalInterface (κ : CubicFormat) where
  valid : (K d M : ℕ) → QuantState κ d M → Prop
  select : ∀ {K d p : ℕ}, 5 ≤ K →
    ∀ (D : Fin κ.numColors → ℕ), (∀ c, D c ≤ d) →
    ∀ f : CubicForm κ D (Fin p), CubicInv f → f ≠ 0 →
    ∃ (M : ℕ) (s : QuantState κ d M),
      valid K d M s ∧ s.p = p ∧ (∀ r, CubicSurvives s.f r → CubicSurvives f r)
  localDrop : ∀ {K d M : ℕ}, 5 ≤ K →
    ∀ s : QuantState κ d M, valid K d M s → p0Param 4000 K ≤ s.p →
    ∃ s' : QuantState κ d M,
      valid K d M s' ∧ s'.p < s.p ∧
      (1 / 2 + 1 / (30 * (K : ℝ)) ≤
        statePhi K s - statePhi K s' + lambdaParam K * ((s.p - s'.p : ℕ) : ℝ)) ∧
      (∀ r, CubicSurvives s'.f r → CubicSurvives s.f (r + 1))

/-- Section 7 uniform worst-case covering bound:
for every `K >= 5`, `p <= K * d`, and `p0Param 4000 K <= d / (100 * K)`,
`W_cubic kappa p d <= 2 * d - d / (20 * K)`. -/
theorem quant_W_bound {κ : CubicFormat} (I : QuantLocalInterface κ)
    {K d p : ℕ} (hK : 5 ≤ K)
    (hp : (p : ℝ) ≤ (K : ℝ) * (d : ℝ))
    (hp0 : (p0Param 4000 K : ℝ) ≤ (d : ℝ) / (100 * (K : ℝ))) :
    (W_cubic κ p d : ℝ) ≤ 2 * (d : ℝ) - (d : ℝ) / (20 * (K : ℝ)) := by
  let B : ℝ := 2 * (d : ℝ) - (d : ℝ) / (20 * (K : ℝ))
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hK5 : (5 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hBnn : 0 ≤ B := by
    unfold B
    have hdiv : (d : ℝ) / (20 * (K : ℝ)) ≤ (d : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    linarith [Nat.cast_nonneg (α := ℝ) d]
  refine le_trans ?_ (Nat.floor_le hBnn)
  apply Nat.cast_le.mpr
  apply W_cubic_le
  intro D hD f hf hne
  obtain ⟨M, s, hs_valid, hs_p, hlift⟩ := I.select hK D hD f hf hne
  obtain ⟨r, hcov, hr_le⟩ := telescope_local_drop
    (valid := I.valid K d M) (size := QuantState.p) (pot := statePhi K)
    (covers := fun t r => CubicSurvives t.f r)
    (K := K) (p0 := p0Param 4000 K) (by omega)
    (fun t => statePhi_nonneg (by omega) t)
    (fun t _ => cubicSurvives_self t.inv t.ne)
    (fun t ht hge => I.localDrop hK t ht hge)
    s hs_valid
  have hpot_s : statePhi K s ≤ (d : ℝ) + (1 / 2) * sigmaParam K * (s.p : ℝ) :=
    statePhi_le (by omega) s
  rw [hs_p] at hr_le hpot_s
  have hr_B : (r : ℝ) ≤ B := telescoped_budget_le hK hp hp0 hpot_s hr_le
  have hr_fl : r ≤ ⌊B⌋₊ := Nat.le_floor hr_B
  obtain ⟨L, hL, hlen, hLne⟩ := hlift r hcov
  exact ⟨L, hL, hlen.trans hr_fl, hLne⟩

/-- **Main Theorem (Equation 1)** across all three cubic formats `kappa in {(1,1,1), (2,1), (3)}`:
there exist absolute constants `c0, c1 > 0` such that for all sufficiently large `d` and every
`r >= 2 * d - c0 * d / log (log d)`:
1. no nonzero homogeneous polynomial of degree `p <= c1 * d * log (log d)` vanishes on `sigma_r`,
2. `alphaDeg kappa d r > floor (c1 * d * log (log d))`. -/
theorem quant_endpoint_rate (κ : CubicFormat) (I : QuantLocalInterface κ) :
    ∃ c0 c1 : ℝ, 0 < c0 ∧ 0 < c1 ∧
      ∀ᶠ d : ℕ in atTop, ∀ r : ℕ,
        2 * (d : ℝ) - c0 * (d : ℝ) / Real.log (Real.log (d : ℝ)) ≤ (r : ℝ) →
        (∀ p : ℕ, (p : ℝ) ≤ c1 * (d : ℝ) * Real.log (Real.log (d : ℝ)) →
          CubicNoEquation κ (balancedDim κ d) r p) ∧
        ((⌊c1 * (d : ℝ) * Real.log (Real.log (d : ℝ))⌋₊ : WithTop ℕ) < alphaDeg κ d r) := by
  have hspec := eq1_specialization
    (p0 := p0Param 4000)
    (C_p := 2003000 + 16 * 4000)
    (by norm_num)
    (fun K hK => log_log_p0_linear (by norm_num : (1 : ℝ) ≤ 4000) hK)
    (fun K hK => p0Param_ge_two (by norm_num : (0 : ℝ) ≤ 4000) hK)
    (W := W_cubic κ)
    (fun K hK d p hp hp0 => quant_W_bound I hK hp hp0)
  obtain ⟨c0, c1, hc0, hc1, hev⟩ := hspec
  have hloglog_top : Tendsto (fun d : ℕ => Real.log (Real.log (d : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hll_pos : ∀ᶠ d : ℕ in atTop, 0 < Real.log (Real.log (d : ℝ)) :=
    hloglog_top.eventually (eventually_gt_atTop 0)
  refine ⟨c0, c1, hc0, hc1, ?_⟩
  filter_upwards [hev, hll_pos] with d hd hll r hr
  have hnoeq : ∀ p : ℕ, (p : ℝ) ≤ c1 * (d : ℝ) * Real.log (Real.log (d : ℝ)) →
      CubicNoEquation κ (balancedDim κ d) r p :=
    fun p hp => W_cubic_no_equation (fun _ => le_rfl) (hd r p hr hp)
  refine ⟨hnoeq, lt_alphaDeg_iff.mpr fun p hp => hnoeq p ?_⟩
  exact (Nat.cast_le.mpr hp).trans (Nat.floor_le (by positivity))

end MainEndpointAssembly

end SecantQuant
