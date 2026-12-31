module

public import Lemmata.BoundedIndependence.FixedHost.Local.Margin
public import BinaryMatroid.Factorization
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! The analytic results of Section 2 of the main paper in their printed form: absolute
constants `c` and `C`, a noise parameter `0 < s < 1`, and the nonnegative and positive
semidefinite ranks of the extended-formulation core. The formal estimates of `FixedHost` are
stated with the rate `speed u` for `s = e^{-u}`; here it is bounded below by `κ0 (1-s)^{3/2}`. -/
noncomputable section
open Finset FixedHost FixedHost.Rank BinaryMatroid.Lifts
open scoped BigOperators
open Real (exp log)
namespace Method

/-- The absolute constant in the exponent of the printed estimates. -/
def κ0 : ℝ := (1/32 : ℝ)^(3/2:ℝ) / (4*(2*Improve.big+1))

lemma κ0_pos : 0 < κ0 := by
  have := Improve.big_pos
  unfold κ0; positivity

/-- For `s = e^{-u}` the rate of the formal estimates is at least `κ0 (1-s)^{3/2}`. -/
lemma speed_ge {u : ℝ} (hu : 0 < u) : κ0 * (1 - rho u)^(3/2:ℝ) ≤ speed u := by
  set a := rho (u/16) with ha
  have ha0 : 0 < a := rho_pos _
  have ha1 : a ≤ 1 := rho_le (by linarith)
  have hpow : rho u = a^16 := by
    rw [ha, rho, rho, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ a - 1 by linarith) 16
  have h1 : 1 - rho u ≤ 16 * (1 - a) := by
    rw [hpow]; push_cast at hb; nlinarith
  have h2 : 0 ≤ 1 - rho u := by linarith [rho_le hu.le]
  have h3 : (1 - rho u)/32 ≤ (1 - a)/(1 + a) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  have hD : 0 < 4*(2*Improve.big+1) := by have := Improve.big_pos; positivity
  have key : ((1 - rho u)/32)^(3/2:ℝ) ≤ ((1 - a)/(1 + a))^(3/2:ℝ) :=
    Real.rpow_le_rpow (by positivity) h3 (by norm_num)
  have hm : (1/32:ℝ)^(3/2:ℝ) * (1 - rho u)^(3/2:ℝ) = ((1 - rho u)/32)^(3/2:ℝ) := by
    rw [← Real.mul_rpow (by norm_num) h2]; congr 1; ring
  calc κ0 * (1 - rho u)^(3/2:ℝ)
      = ((1/32:ℝ)^(3/2:ℝ) * (1 - rho u)^(3/2:ℝ)) / (4*(2*Improve.big+1)) := by
        unfold κ0; ring
    _ = ((1 - rho u)/32)^(3/2:ℝ) / (4*(2*Improve.big+1)) := by rw [hm]
    _ ≤ ((1 - a)/(1 + a))^(3/2:ℝ) / (4*(2*Improve.big+1)) :=
        div_le_div_of_nonneg_right key hD.le
    _ = speed u := by simp only [speed, gain, ha]

/-- `s = e^{-u}` for `u = -log s`. -/
lemma rho_neg_log {s : ℝ} (hs : 0 < s) : rho (-log s) = s := by
  simp [rho, Real.exp_log hs]

lemma neg_log_pos {s : ℝ} (hs : 0 < s) (hs' : s < 1) : 0 < -log s := by
  have := Real.log_neg hs hs'; linarith

/-- The exponent comparison used repeatedly: a smaller rate gives a smaller left side. -/
lemma exp_compare {δ a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d) {B : ℝ} (hB : 0 ≤ B)
    (h : 0 ≤ δ → δ * exp (b * d) ≤ B) : δ * exp (a * d) ≤ B := by
  rcases le_or_gt 0 δ with hδ | hδ
  · refine le_trans ?_ (h hδ)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hd)) hδ
  · have : δ * exp (a * d) < 0 := mul_neg_of_neg_of_pos hδ (Real.exp_pos _)
    linarith

section Factors
variable {X Y : Type} {M : X → Y → ℝ}

/-- A nonnegative factorization of the core library as factors of `FixedHost`. -/
lemma nnFactors_of_rank {r : ℕ} (h : nonnegRank (M : Matrix X Y ℝ) ≤ r) :
    Nonempty (NNFactors M (Fin r)) := by
  obtain ⟨T, U, hT, hU, hTU⟩ := nonnegRank_le_iff.mp h
  exact ⟨⟨fun i x => T x i, fun i y => U i y, fun i x => hT x i, fun i y => hU i y,
    fun x y => hTU x y⟩⟩

/-- A positive semidefinite factorization of the core library as factors of `FixedHost`. -/
lemma psdFactors_of_rank {r : ℕ} (h : psdRank (M : Matrix X Y ℝ) ≤ r) :
    Nonempty (PSD.Factors M (Fin r)) := by
  obtain ⟨A, B, hA, hB, hAB⟩ := psdRank_le_iff.mp h
  exact ⟨⟨A, B, hA, hB, fun x y => (hAB x y).trans (PSD.pair_trace _ (hB y).isHermitian).symm⟩⟩
end Factors

/-- **Theorem 2.1 (rank lower bound), printed form.** Uniform indices; the column polynomials
need values at most one at the row words, and a factorization supplies nonnegativity. -/
theorem rank_lower_bound :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {I X Y : Type} [DecidableEq I] [Fintype I] [Fintype X] [Fintype Y] [Nonempty X]
        [Nonempty Y] (φ : X → Cube I) (ψ : Y → Cube I) (d : ℕ),
        UniformTo φ (2*d) → UniformTo ψ (2*d) →
        ∀ (M : X → Y → ℝ) (F : Y → Rank.Field I), (∀ y, Local.Degree d (F y)) →
        (∀ x y, M x y = F y (φ x)) → (∀ x y, M x y ≤ 1) →
        ∀ s δ : ℝ, 0 < s → s < 1 → (𝔼 y, noise (s^2) (F y) (ψ y)) ≤ -δ →
          (∀ r : ℕ, nonnegRank (M : Matrix X Y ℝ) ≤ r →
            δ * exp (c * d * (1 - s)^(3/2:ℝ)) ≤ C * r) ∧
          (∀ r : ℕ, psdRank (M : Matrix X Y ℝ) ≤ r →
            δ * exp (c * d * (1 - s)^(3/2:ℝ)) ≤ C * r^2) := by
  refine ⟨κ0, 54, κ0_pos, by norm_num, ?_⟩
  intro I X Y _ _ _ _ _ _ φ ψ d hφ hψ M F hF he h1 s δ hs0 hs1 hn
  set u := -log s with hu_def
  have hu : 0 < u := neg_log_pos hs0 hs1
  have hrho : rho u = s := rho_neg_log hs0
  have W : Local.Witness φ ψ M d u δ := ⟨h1, F, hF, he, by rw [hrho]; exact hn⟩
  have hrate : κ0 * (1 - s)^(3/2:ℝ) ≤ speed u := by rw [← hrho]; exact speed_ge hu
  have hab : κ0 * d * (1 - s)^(3/2:ℝ) = (κ0 * (1 - s)^(3/2:ℝ)) * d := by ring
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨G⟩ := nnFactors_of_rank hr
    have h := W.nonnegative hφ hψ le_rfl hu G
    rw [Fintype.card_fin] at h
    rw [hab]
    exact exp_compare hrate (Nat.cast_nonneg d) (by positivity) fun _ => by linarith
  · obtain ⟨G⟩ := psdFactors_of_rank hr
    have h := W.semidefinite hφ hψ le_rfl hu G
    rw [Fintype.card_fin] at h
    rw [hab]
    exact exp_compare hrate (Nat.cast_nonneg d) (by positivity) fun _ => h

