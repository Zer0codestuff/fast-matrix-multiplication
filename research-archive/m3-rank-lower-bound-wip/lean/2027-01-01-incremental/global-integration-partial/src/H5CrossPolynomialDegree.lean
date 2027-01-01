import H5CommonKernelGCD
import H5PrimitiveResponse

/-! Degree accounting for the two-row affine adjugate numerator.
A primitive common factor can only have smaller degree than any
other polynomial quotient of the same numerator. -/
noncomputable section
namespace M3Integration
open Classical Polynomial
open scoped Matrix BigOperators
variable {F:Type*} [Field F]

theorem polynomialCross3_degree (a b:Fin 3→F[X]) (da db:Nat)
    (ha:∀i,(a i).natDegree≤da) (hb:∀i,(b i).natDegree≤db) (j:Fin 3):
    (polynomialCross3 a b j).natDegree≤da+db := by
  have h(i k:Fin 3):(a i*b k).natDegree≤da+db:=natDegree_mul_le_of_le (ha i) (hb k)
  fin_cases j
  · change (a 1*b 2-a 2*b 1).natDegree≤_
    simpa only [max_self] using natDegree_sub_le_of_le (h 1 2) (h 2 1)
  · change (a 2*b 0-a 0*b 2).natDegree≤_
    simpa only [max_self] using natDegree_sub_le_of_le (h 2 0) (h 0 2)
  · change (a 0*b 1-a 1*b 0).natDegree≤_
    simpa only [max_self] using natDegree_sub_le_of_le (h 0 1) (h 1 0)

theorem primitive_quotient_degree_le {J:Type*} [Fintype J]
    (N Q: J→F[X]) (g p:F[X]) (hg:g≠0) (hp:p≠0)
    (hN:N≠0) (hPrim:PrimitiveVector N)
    (hfac:∀j,g*N j=p*Q j)
    (d:Nat) (hQ:∀j,(Q j).natDegree≤d):
    ∀j,(N j).natDegree≤d := by
  have hcross:∀i j,N i*Q j=N j*Q i:=by
    intro i j
    apply mul_left_cancel₀ hp
    calc
      p*(N i*Q j)=N i*(p*Q j):=by ring
      _=N j*(p*Q i):=by rw [←hfac j,←hfac i];ring
      _=p*(N j*Q i):=by ring
  obtain ⟨c,hc⟩:=primitiveVector_proportional N Q hN hPrim hcross
  have hc0:c≠0:=by
    intro hz
    apply hN
    funext j
    have hh:=hfac j
    rw [hc,hz,zero_mul,mul_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left hg
  intro j
  by_cases hj:N j=0
  · simp [hj]
  · have hh:=hQ j
    rw [hc,Polynomial.natDegree_mul hc0 hj] at hh
    omega

def crossNumerator (h a b:Fin 3→F[X]) (c d:F[X]):Fin 2×Fin 3→F[X]:=
  fun j=>![polynomialCross3 a b,polynomialCross3 (c • b-d • a) h] j.1 j.2

theorem affine_cross_multipliers (a b k:Fin 3→F[X]) (c d p:F[X])
    (hW:c • b-d • a=p • k):
    c • polynomialCross3 a b=p • polynomialCross3 a k ∧
      d • polynomialCross3 a b=p • polynomialCross3 b k := by
  constructor
  · calc
      _=polynomialCross3 a (c • b-d • a):=by
        funext j;fin_cases j <;> simp [polynomialCross3,Pi.smul_apply,smul_eq_mul,Pi.sub_apply] <;>ring
      _=polynomialCross3 a (p • k):=by rw [hW]
      _=_:=cross3_coordinate_factor a k p
  · calc
      _=polynomialCross3 b (c • b-d • a):=by
        funext j;fin_cases j <;> simp [polynomialCross3,Pi.smul_apply,smul_eq_mul,Pi.sub_apply] <;>ring
      _=polynomialCross3 b (p • k):=by rw [hW]
      _=_:=cross3_coordinate_factor b k p

end M3Integration
#print axioms M3Integration.polynomialCross3_degree
#print axioms M3Integration.primitive_quotient_degree_le
#print axioms M3Integration.affine_cross_multipliers
