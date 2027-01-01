import Mathlib.Algebra.MvPolynomial.Funext

/-! A polynomial identity valid on a single nonempty polynomial
open set is literal. No characteristic or separability assumption. -/
namespace M3Integration
open MvPolynomial
variable {K σ:Type*} [Field K] [Infinite K] [Finite σ]

theorem polynomial_vanish_of_open
    (p f:MvPolynomial σ K) (hp:p≠0)
    (h:∀ x:σ→K,eval x p≠0→eval x f=0) : f=0 := by
  have he:p*f=0:=MvPolynomial.funext (fun x=>by
    rw [map_mul,map_zero]
    by_cases hx:eval x p=0
    · rw [hx,zero_mul]
    · rw [h x hx,mul_zero])
  exact (mul_eq_zero.mp he).resolve_left hp

theorem polynomial_open_nonempty (p:MvPolynomial σ K) (hp:p≠0) :
    ∃ x:σ→K,eval x p≠0 := by
  by_contra! h
  exact hp (MvPolynomial.funext (fun x=>by rw [h,map_zero]))

set_option pp.fullNames true
#print axioms polynomial_vanish_of_open
#print axioms polynomial_open_nonempty
end M3Integration
