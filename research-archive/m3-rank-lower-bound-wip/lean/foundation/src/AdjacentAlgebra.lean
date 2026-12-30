import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Roots
/-! Elementary two-coordinate locally dependent maps and quadratic
restriction used in the adjacent-pivot obstruction. -/
namespace M3Pointcap
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Two pointwise dependent two-coordinate maps are proportional if the
first has a surjective pair of coordinates. No restriction is made on the
second map at the kernel of the first. -/
theorem two_coord_LLD
    (a b c d : V →ₗ[K] K) (x y : V)
    (hax : a x = 1) (hbx : b x = 0) (hay : a y = 0) (hby : b y = 1)
    (hdet : ∀ v, a v * d v = b v * c v) :
    ∃ t : K, ∀ v, c v = t * a v ∧ d v = t * b v := by
  have hdx : d x = 0 := by
    simpa [hax,hbx] using hdet x
  have hcy : c y = 0 := by
    simpa [hay,hby] using (hdet y).symm
  have hdy : d y = c x := by
    simpa [map_add,hax,hbx,hay,hby,hdx,hcy] using hdet (x+y)
  have hker (z : V) (haz : a z = 0) (hbz : b z = 0) :
      c z = 0 ∧ d z = 0 := by
    constructor
    · simpa [map_add,hay,hby,haz,hbz,hcy] using (hdet (y+z)).symm
    · simpa [map_add,hax,hbx,haz,hbz,hdx] using hdet (x+z)
  refine ⟨c x, fun v => ?_⟩
  let z := v - a v • x - b v • y
  have haz : a z = 0 := by
    simp [z,map_sub,map_smul,smul_eq_mul,hax,hay]
  have hbz : b z = 0 := by
    simp [z,map_sub,map_smul,smul_eq_mul,hbx,hby]
  obtain ⟨hcz,hdz⟩ := hker z haz hbz
  simp [z,map_sub,map_smul,smul_eq_mul,hcy] at hcz
  simp [z,map_sub,map_smul,smul_eq_mul,hdx,hdy] at hdz
  constructor
  · linear_combination hcz
  · linear_combination hdz

open Polynomial
variable {I : Type*} [Fintype I]
/-- Three distinct affine nodes on a quadratic restriction force all
coefficients to vanish. More than three nodes are also allowed. -/
theorem quadratic_coeffs_zero (nodes : I → K) (hnodes : Function.Injective nodes)
    (hcard : 2 < Fintype.card I) (a b c : K)
    (h : ∀ i, a * (nodes i)^2 + b * nodes i + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  let p : K[X] := C a * X^2 + C b * X + C c
  have hdeg : p.natDegree ≤ 2 := by
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · exact (natDegree_mul_le).trans (by simp)
      · exact natDegree_mul_le.trans (by simp)
    · simp
  have he : ∀ i, p.eval (nodes i) = 0 := by
    intro i
    simpa [p] using h i
  have hz := eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hnodes he
    (lt_of_le_of_lt hdeg hcard)
  have h₂ := congrArg (fun f : K[X] => f.coeff 2) hz
  have h₁ := congrArg (fun f : K[X] => f.coeff 1) hz
  have h₀ := congrArg (fun f : K[X] => f.coeff 0) hz
  exact ⟨by simpa [p] using h₂,by simpa [p] using h₁,by simpa [p] using h₀⟩

/-- When the point at infinity is among the three projective nodes,
the remaining two distinct affine roots suffice. -/
theorem quadratic_at_infinity (a b c x y : K) (hxy : x ≠ y)
    (ha : a = 0) (hx : a*x^2+b*x+c=0) (hy : a*y^2+b*y+c=0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  subst a
  have hb : b*(x-y)=0 := by linear_combination hx-hy
  have hb0 := (mul_eq_zero.mp hb).resolve_right (sub_ne_zero.mpr hxy)
  simp [hb0] at hx
  exact ⟨rfl,hb0,hx⟩

#print axioms two_coord_LLD
#print axioms quadratic_coeffs_zero
#print axioms quadratic_at_infinity
end M3Pointcap
