module

public import Lemmata.BoundedIndependence.FixedHost.PSD.Determinant
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.PSD
open Finset Matrix
open scoped BigOperators MatrixOrder
open Real (exp)

/-! A quantitative lower bound on real positive semidefinite rank for
any pair of finite t-wise uniform encodings of the cube. -/

variable {I X Y R : Type} [DecidableEq I] [Fintype I] [Fintype X] [Fintype Y]
  [Fintype R] {M : X → Y → ℝ}

lemma signed_matrix (φ : X → Cube I) (ψ : Y → Cube I) (d : ℕ) (s : ℝ)
    (F : Factors M R) :
    signed φ ψ d s M = cross (compress φ d s F.left) (compress ψ d s F.right) := by
  let T := fun (i j : R) x y => entry F.left i j x * entry F.right i j y
  have he : M = fun x y => ∑ i, ∑ j, T i j x y := funext fun x => funext (F.value x)
  refine (congrArg (signed φ ψ d s) he).trans ?_
  rw [signed_sum,cross_entries]
  exact sum_congr rfl fun i _ => by
    rw [signed_sum]
    exact sum_congr rfl fun j _ =>
      signed_mul φ ψ d s (entry F.left i j) (entry F.right i j)

variable {φ : X → Cube I} {ψ : Y → Cube I} [Nonempty X] [Nonempty Y]
  {t d : ℕ} {u η : ℝ}

theorem factor_test (hφ : UniformTo φ t) (hψ : UniformTo ψ t) (hd : 2*d ≤ t)
    (hu : 0 < u) (F : Factors M R) (hM : ∀ x y, M x y ≤ 1) :
    -(54 * exp (-(speed u*d)) * (Fintype.card R:ℝ)^2) ≤ signed φ ψ d (rho u) M := by
  classical
  obtain ⟨G,hl,hr⟩ := balance F hM
  rw [signed_matrix φ ψ d (rho u) G]
  refine le_trans ?_ (lower_pair hφ hψ hd hu G.left_pos G.right_pos)
  have he := mul_le_mul hl hr (size_nn _) zero_le_one
  have hh := mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 54 * Fintype.card R * exp (-(speed u*d)))
  linarith

end FixedHost.Rank.PSD
