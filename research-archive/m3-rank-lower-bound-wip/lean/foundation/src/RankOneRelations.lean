import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
/-! Elementary small-support rank-one relations used in the point-capacity proof.
No statement of the complete point-capacity theorem is asserted here. -/
namespace M3Pointcap
variable {K : Type*} [Field K] {P Q : Type*}

theorem exists_nonzero_coord {x : P → K} (hx : x ≠ 0) :
    ∃ i, x i ≠ 0 := by
  classical
  by_contra h
  apply hx
  funext i
  by_contra hn
  exact h ⟨i, hn⟩

/-- Vanishing of all pairwise minors with one nonzero column. -/
theorem proportional_of_cross {x y : P → K} (hx : x ≠ 0)
    (h : ∀ i j, x i * y j = x j * y i) :
    ∃ c : K, ∀ j, y j = c * x j := by
  obtain ⟨i, hi⟩ := exists_nonzero_coord hx
  refine ⟨y i / x i, fun j => ?_⟩
  field_simp [hi]
  linear_combination h i j

/-- A full-support dependence among three nonzero simple matrix dyads
has a common factor line on one side. The scalar coefficients are already
absorbed into the left or right factors. -/
theorem three_simple_relation
    (x₁ x₂ x₃ : P → K) (y₁ y₂ y₃ : Q → K)
    (hx₁ : x₁ ≠ 0) (hy₃ : y₃ ≠ 0)
    (h : ∀ i j, x₁ i * y₁ j + x₂ i * y₂ j + x₃ i * y₃ j = 0) :
    (∃ c₂ c₃ : K, (∀ i, x₂ i = c₂ * x₁ i) ∧
      (∀ i, x₃ i = c₃ * x₁ i)) ∨
    (∃ c₁ c₂ : K, (∀ j, y₁ j = c₁ * y₃ j) ∧
      (∀ j, y₂ j = c₂ * y₃ j)) := by
  classical
  by_cases hc : ∀ i j, x₁ i * x₂ j = x₁ j * x₂ i
  · obtain ⟨c, h₂⟩ := proportional_of_cross hx₁ hc
    obtain ⟨j, hj⟩ := exists_nonzero_coord hy₃
    left
    refine ⟨c, -(y₁ j + c * y₂ j) / y₃ j, h₂, fun i => ?_⟩
    have hh := h i j
    rw [h₂ i] at hh
    field_simp [hj]
    linear_combination hh
  · push Not at hc
    obtain ⟨i, j, hij⟩ := hc
    have hd : x₁ i * x₂ j - x₁ j * x₂ i ≠ 0 := sub_ne_zero.mpr hij
    right
    refine ⟨(x₂ i * x₃ j - x₂ j * x₃ i) /
        (x₁ i * x₂ j - x₁ j * x₂ i),
      (x₁ j * x₃ i - x₁ i * x₃ j) /
        (x₁ i * x₂ j - x₁ j * x₂ i), ?_, ?_⟩
    · intro k
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff hd).2
      linear_combination x₂ j * h i k - x₂ i * h j k
    · intro k
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff hd).2
      linear_combination x₁ i * h j k - x₁ j * h i k

/-- Two nonzero simple dyads summing to zero are proportional on
both sides. The nonzero hypotheses are sufficient to exclude a zero dyad. -/
theorem two_simple_relation
    (x₁ x₂ : P → K) (y₁ y₂ : Q → K)
    (hx₁ : x₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (h : ∀ i j, x₁ i * y₁ j + x₂ i * y₂ j = 0) :
    (∃ c : K, ∀ i, x₂ i = c * x₁ i) ∧
    (∃ d : K, ∀ j, y₁ j = d * y₂ j) := by
  obtain ⟨i,hi⟩ := exists_nonzero_coord hx₁
  obtain ⟨j,hj⟩ := exists_nonzero_coord hy₂
  constructor
  · refine ⟨-y₁ j / y₂ j, fun k => ?_⟩
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hj).2
    linear_combination h k j
  · refine ⟨-x₂ i / x₁ i, fun k => ?_⟩
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hi).2
    linear_combination h i k

#print axioms two_simple_relation
#print axioms exists_nonzero_coord
#print axioms proportional_of_cross
#print axioms three_simple_relation
end M3Pointcap
