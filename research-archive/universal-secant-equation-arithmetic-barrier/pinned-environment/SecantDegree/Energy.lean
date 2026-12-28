import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.GroupTheory.Perm.Support.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace SecantDegree
open Finset Equiv
open scoped ComplexConjugate InnerProductSpace

variable {X J : Type} [Fintype X]

def dot (f g : X → ℂ) := ∑ x, g x * conj (f x)
def energy (f : X → ℂ) := (dot f f).re
def pair (f g : X → ℂ) := (dot f g).re

theorem energy_eq (f : X → ℂ) : energy f = ∑ x, ‖f x‖ ^ 2 := by
  simp [energy, dot, Complex.re_sum, Complex.mul_conj, Complex.sq_norm]

theorem energy_nonneg (f : X → ℂ) : 0 ≤ energy f := by
  rw [energy_eq]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem energy_pos {f : X → ℂ} (h : f ≠ 0) : 0 < energy f := by
  rw [energy_eq]
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨x,mem_univ _,sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)⟩

@[simp] theorem energy_zero : energy (0 : X → ℂ) = 0 := by simp [energy_eq]

theorem pair_sum (s : Finset J) (f : X → ℂ) (g : J → X → ℂ) :
    pair f (fun x => ∑ j ∈ s, g j x) = ∑ j ∈ s, pair f (g j) := by
  simp only [pair, dot, Complex.re_sum, sum_mul]
  rw [sum_comm]

theorem dot_swap (u : Perm X) (hu : Function.Involutive u) (f g : X → ℂ) :
    dot (f ∘ u) g = dot f (g ∘ u) := by
  exact Fintype.sum_equiv u _ _ fun x => by simp [hu x]

theorem pair_swap (u : Perm X) (hu : Function.Involutive u) (f g : X → ℂ) :
    pair (f ∘ u) g = pair f (g ∘ u) := congrArg Complex.re (dot_swap u hu f g)

theorem swap_real (u : Perm X) (hu : Function.Involutive u) (f : X → ℂ) :
    (dot f (f ∘ u)).im = 0 := by
  have h : conj (dot f (f ∘ u)) = dot f (f ∘ u) := by
    conv => rhs; rw [← dot_swap u hu]
    simp [dot, mul_comm]
  have := congrArg Complex.im h
  simp only [Complex.conj_im] at this
  linarith

variable [Fintype J]

def starSum (u : J → Perm X) (f : X → ℂ) (x : X) := ∑ j, f (u j x)

def starOp (u : J → Perm X) : Module.End ℂ (EuclideanSpace ℂ X) where
  toFun f := WithLp.toLp 2 (starSum u f)
  map_add' f g := by ext; simp [starSum,sum_add_distrib]
  map_smul' c f := by ext; simp [starSum,mul_sum]

theorem star_symmetric (u : J → Perm X) (hu : ∀ j, Function.Involutive (u j)) :
    (starOp u).IsSymmetric := by
  intro f g
  simp only [PiLp.inner_apply, RCLike.inner_apply, starOp, LinearMap.coe_mk, AddHom.coe_mk,
    starSum, map_sum, mul_sum, sum_mul]
  rw [sum_comm, sum_comm (s := univ) (t := (univ : Finset J)) (f := fun x j =>
    g (u j x) * conj (f x))]
  exact sum_congr rfl fun j _ => dot_swap _ (hu j) _ _

/-- A lower bound checked on nonzero eigenfunctions suffices. -/
theorem spectral_bound (u : J → Perm X) (hu : ∀ j, Function.Involutive (u j)) (b : ℝ)
    (test : ∀ (f : X → ℂ) (a : ℝ), f ≠ 0 → (∀ x, starSum u f x = a * f x) → b ≤ a)
    (f : X → ℂ) : b * energy f ≤ pair f (starSum u f) := by
  let h := star_symmetric u hu
  let B := h.eigenvectorBasis rfl
  let v : EuclideanSpace ℂ X := WithLp.toLp 2 f
  change b * (⟪v,v⟫_ℂ).re ≤ (⟪v,starOp u v⟫_ℂ).re
  rw [← B.sum_inner_mul_inner, ← B.sum_inner_mul_inner v (starOp u v), Complex.re_sum,
    Complex.re_sum, mul_sum]
  apply sum_le_sum
  intro i _
  have bound : b ≤ h.eigenvalues rfl i := by
    apply test (B i)
    · intro he
      exact B.toBasis.ne_zero i (by ext x; exact congrFun he x)
    · intro x
      exact congrArg (fun w : EuclideanSpace ℂ X => w x) (h.apply_eigenvectorBasis rfl i)
  have e := h.eigenvectorBasis_apply_self_apply rfl v i
  simp only [OrthonormalBasis.repr_apply_apply] at e
  rw [show ⟪B i,starOp u v⟫_ℂ = _ from e, ← inner_conj_symm (𝕜 := ℂ) (B i) v,
    mul_left_comm, Complex.mul_conj, Complex.ofReal_re]
  change _ ≤ (Complex.ofReal (h.eigenvalues rfl i) * Complex.ofReal _).re
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right bound (Complex.normSq_nonneg _)

end SecantDegree
