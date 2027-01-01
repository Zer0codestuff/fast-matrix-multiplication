import HinvPrimitiveRankOne
import HinvBinaryDegreeRigidity

/-! A nonzero degree-one polynomial over a field is prime directly
by additivity of total degree, requiring no quadratic-specific API. -/
noncomputable section
namespace M3Integration
open MvPolynomial
variable {K X:Type*} [Field K]

theorem totalDegree_one_irreducible (p:MvPolynomial X K) (hp:p.totalDegree=1):Irreducible p := by
  have hp0:p≠0:=by intro hz;rw [hz,totalDegree_zero] at hp;omega
  rw [irreducible_iff]
  refine ⟨?_,?_⟩
  · intro hu
    obtain ⟨u,rfl⟩:=hu
    have hh:=totalDegree_mul_of_isDomain (Units.ne_zero u) (Units.ne_zero u⁻¹)
    have he:(u:MvPolynomial X K)*(↑u⁻¹:MvPolynomial X K)=1:=by simp
    rw [he,totalDegree_one] at hh
    omega
  · intro a b he
    have ha:a≠0:=by intro hz;apply hp0;rw [he,hz,zero_mul]
    have hb:b≠0:=by intro hz;apply hp0;rw [he,hz,mul_zero]
    have hh:=hp
    rw [he,totalDegree_mul_of_isDomain ha hb] at hh
    have hu:∀q:MvPolynomial X K,q≠0→q.totalDegree=0→IsUnit q:=by
      intro q hq hdeg
      have he: q=C (q.coeff 0):=totalDegree_eq_zero_iff_eq_C.mp hdeg
      have hc:q.coeff 0≠0:=fun hz=>hq (by rw [he,hz,map_zero])
      rw [he]
      exact (isUnit_iff_ne_zero.mpr hc).map C
    by_cases h:a.totalDegree=0
    · exact Or.inl (hu a ha h)
    · exact Or.inr (hu b hb (by omega))

set_option pp.fullNames true
#print axioms totalDegree_one_irreducible
end M3Integration
