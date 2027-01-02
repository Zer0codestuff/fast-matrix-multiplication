import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

open Filter
open scoped Topology
namespace Brezis.RadialEnergy

/-- Actual radial energy derivative, from the classical scalar radial equation. -/
theorem energy_hasDerivAt (y F f : ℝ → ℝ) (r A : ℝ)
    (hy : DifferentiableAt ℝ y r)
    (hv : HasDerivAt (deriv y) (f (y r)-A*deriv y r) r)
    (hF : HasDerivAt F (f (y r)) (y r)) :
    HasDerivAt (fun t => (deriv y t)^2/2-F (y t)) (-A*(deriv y r)^2) r := by
  have hy' := hy.hasDerivAt
  have h1 := (hv.pow 2).div_const 2
  have h2 := hF.comp r hy'
  convert h1.sub h2 using 1
  · funext t; rfl
  · norm_num; ring

/-- The nondecreasing outward radial flux when the reaction is nonnegative. -/
theorem radial_flux_hasDerivAt (y f : ℝ → ℝ) (r : ℝ) (m : ℕ) (hr : 0 < r)
    (hv : HasDerivAt (deriv y) (f (y r)-(m:ℝ)/r*deriv y r) r) :
    HasDerivAt (fun t => t^m*deriv y t) (r^m*f (y r)) r := by
  have hp := (hasDerivAt_id r).fun_pow m
  convert hp.mul hv using 1
  · funext t; rfl
  · cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.cast_succ, Nat.add_sub_cancel, pow_succ, id_eq, mul_one]
      field_simp [hr.ne'] <;> ring

/-- The exact inverse-height speed difference, using the common primitive F. -/
theorem speed_difference (v₁ v₂ g₁ g₂ F : ℝ)
    (h₁ : v₁^2 = 2*(F-g₁)) (h₂ : v₂^2 = 2*(F-g₂))
    (hpos : 0 < v₁+v₂) :
    v₂-v₁ = -2*(g₂-g₁)/(v₁+v₂) := by
  apply (eq_div_iff hpos.ne').2
  nlinarith

/-- Exact signed coupled inverse-radius ODE for the difference of two radial solutions. -/
theorem inverse_difference_jet (v₁ v₂ r₁ r₂ g₁ g₂ F m : ℝ)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h₁ : v₁^2 = 2*(F-g₁)) (h₂ : v₂^2 = 2*(F-g₂)) :
    m*v₂/r₂-m*v₁/r₁ = -(2*m/(r₂*(v₁+v₂)))*(g₂-g₁) +
      (m*v₁/(r₁*r₂))*(r₁-r₂) ∧
    1/v₁-1/v₂ = -(2/(v₁*v₂*(v₁+v₂)))*(g₂-g₁) := by
  have hpos : 0 < v₁+v₂ := add_pos hv₁ hv₂
  have hs := speed_difference v₁ v₂ g₁ g₂ F h₁ h₂ hpos
  constructor
  · calc
      _ = m/r₂*(v₂-v₁) + (m*v₁/(r₁*r₂))*(r₁-r₂) := by
        field_simp [hr₁.ne', hr₂.ne'] <;> ring
      _ = _ := by
        rw [hs]
        field_simp [hr₁.ne', hr₂.ne', hpos.ne'] <;> ring
  · calc
      _ = (v₂-v₁)/(v₁*v₂) := by
        field_simp [hv₁.ne',hv₂.ne'] <;> ring
      _ = _ := by
        rw [hs]
        field_simp [hv₁.ne',hv₂.ne',hpos.ne'] <;> ring

/-- The two-norm Volterra conclusion by a scalar iterate bound, avoiding an
    assumed Neumann solution or completeness theorem for weighted spaces.
    `hK` is the affine positive-operator bound to be instantiated by the
    actual two nested integrals and KO tail estimates. -/
theorem two_weight_contraction (S : Set ℝ) (F v Kv : ℝ → ℝ) (q C M : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hbase : ∀ t ∈ S, v t ≤ M*F t)
    (hv : ∀ t ∈ S, v t ≤ C+Kv t)
    (hK : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
       (∀ t ∈ S, v t ≤ a+b*F t) → ∀ t ∈ S, Kv t ≤ q*a+q*b*F t) :
    ∀ t ∈ S, v t ≤ C/(1-q) := by
  let A := C/(1-q)
  have hden : 0 < 1-q := sub_pos.mpr hq1
  have hA : 0 ≤ A := div_nonneg hC hden.le
  have hfix : C+q*A=A := by
    dsimp [A]
    field_simp [hden.ne']
    ring
  have hit : ∀ k : ℕ, ∀ t ∈ S, v t ≤ A+(M*q^k)*F t := by
    intro k
    induction k with
    | zero =>
      intro t ht
      simp only [pow_zero,mul_one]
      linarith [hbase t ht]
    | succ k ih =>
      intro t ht
      have hh := hK A (M*q^k) hA (mul_nonneg hM (pow_nonneg hq0 _)) ih t ht
      calc
        v t ≤ C+Kv t := hv t ht
        _ ≤ C+(q*A+q*(M*q^k)*F t) := by linarith
        _ = (C+q*A)+(M*q^(k+1))*F t := by rw [pow_succ]; ring
        _ = A+(M*q^(k+1))*F t := by rw [hfix]
  intro t ht
  have hlim0 : Tendsto (fun k : ℕ => q^k) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hlim : Tendsto (fun k : ℕ => A+(M*q^k)*F t) atTop (𝓝 A) := by
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul hlim0).mul tendsto_const_nhds)
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall (fun k => hit k t ht))

end Brezis.RadialEnergy
