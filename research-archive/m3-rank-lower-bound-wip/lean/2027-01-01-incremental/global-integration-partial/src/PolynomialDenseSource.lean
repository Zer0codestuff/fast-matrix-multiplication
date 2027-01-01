import PolynomialOpenIdentity

/-! A source family is polynomially dense when every nonzero
polynomial admits a member on its nonvanishing locus. This is
exactly the existing common normalized source interface. -/
namespace M3Integration
open MvPolynomial
variable {K σ:Type*} [Field K]

def PolynomiallyDense (Good:(σ→K)→Prop) : Prop :=
  ∀ p:MvPolynomial σ K,p≠0→∃ x,eval x p≠0∧Good x

theorem polynomial_vanish_of_dense (Good:(σ→K)→Prop)
    (hd:PolynomiallyDense Good) (f:MvPolynomial σ K)
    (h:∀ x,Good x→eval x f=0) : f=0 := by
  by_contra hn
  obtain ⟨x,hx,hg⟩:=hd f hn
  exact hx (h x hg)

theorem polynomial_dense_restrict (Good:(σ→K)→Prop)
    (hd:PolynomiallyDense Good) (p:MvPolynomial σ K) (hp:p≠0) :
    PolynomiallyDense (fun x=>Good x∧eval x p≠0) := by
  intro q hq
  obtain ⟨x,hx,hg⟩:=hd (p*q) (mul_ne_zero hp hq)
  rw [map_mul] at hx
  exact ⟨x,(mul_ne_zero_iff.mp hx).2,hg,(mul_ne_zero_iff.mp hx).1⟩

theorem polynomial_open_dense [Infinite K] [Finite σ]
    (p:MvPolynomial σ K) (hp:p≠0) :
    PolynomiallyDense (fun x=>eval x p≠0) := by
  intro q hq
  obtain ⟨x,hx⟩:=polynomial_open_nonempty (p*q) (mul_ne_zero hp hq)
  rw [map_mul] at hx
  exact ⟨x,(mul_ne_zero_iff.mp hx).2,(mul_ne_zero_iff.mp hx).1⟩

set_option pp.fullNames true
#print axioms polynomial_vanish_of_dense
#print axioms polynomial_dense_restrict
#print axioms polynomial_open_dense
end M3Integration
