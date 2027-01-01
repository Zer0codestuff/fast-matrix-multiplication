import QuadraticCompletionGauge
import VandermondeMoments

/-! Five affine Veronese nodes determine the smooth conic for the
purpose of any quadratic pullback through a linear physical gauge.
The proof is just the degree-four Vandermonde identity, valid also
in characteristic two. -/
open scoped Matrix BigOperators
namespace M3Integration
variable {K:Type*} [Field K]

def conicEquation (v:Fin 3→K) : K:=v 0*v 2-v 1*v 1

def pullbackCoeff (L:(Fin 3→K)→ₗ[K](Fin 3→K)) : Fin 5→K :=
  let u:=L (Pi.single 0 1)
  let v:=L (Pi.single 1 1)
  let w:=L (Pi.single 2 1)
  ![u 0*u 2-u 1*u 1,
    u 0*v 2+v 0*u 2-2*u 1*v 1,
    u 0*w 2+v 0*v 2+w 0*u 2-v 1*v 1-2*u 1*w 1,
    v 0*w 2+w 0*v 2-2*v 1*w 1,
    w 0*w 2-w 1*w 1]

theorem pullback_quadratic_coords (L:(Fin 3→K)→ₗ[K](Fin 3→K)) (l m:K) :
    L (binaryQuadratic l m)=l^2 • L (Pi.single 0 1)+(l*m) • L (Pi.single 1 1)+m^2 • L (Pi.single 2 1) := by
  have he:binaryQuadratic l m=l^2 • Pi.single 0 1+(l*m) • Pi.single 1 1+m^2 • Pi.single 2 1 := by
    funext j
    fin_cases j <;> simp [binaryQuadratic,Pi.single_apply,Pi.smul_apply,smul_eq_mul]
  rw [he,map_add,map_add,map_smul,map_smul,map_smul]

theorem conicEquation_pullback (L:(Fin 3→K)→ₗ[K](Fin 3→K)) (l m:K) :
    conicEquation (L (binaryQuadratic l m)) =
      pullbackCoeff L 0*l^4+pullbackCoeff L 1*l^3*m+
      pullbackCoeff L 2*l^2*m^2+pullbackCoeff L 3*l*m^3+pullbackCoeff L 4*m^4 := by
  rw [pullback_quadratic_coords]
  simp [conicEquation,pullbackCoeff,Pi.smul_apply,smul_eq_mul]
  ring

theorem conicEquation_smul (v:Fin 3→K) (c:K) :
    conicEquation (c • v)=c^2*conicEquation v := by
  simp [conicEquation,Pi.smul_apply,smul_eq_mul]
  ring

theorem conicEquation_binary (l m:K) :
    conicEquation (binaryQuadratic l m)=0 := by
  simp [conicEquation,binaryQuadratic]
  ring

theorem conic_eq_zero_of_five (L:(Fin 3→K)→ₗ[K](Fin 3→K))
    (t:Fin 5→K) (ht:Function.Injective t)
    (h:∀ j,conicEquation (L (binaryQuadratic 1 (t j)))=0) :
    ∀ l m,conicEquation (L (binaryQuadratic l m))=0 := by
  have hh (j:Fin 5):∑ k:Fin 5,pullbackCoeff L k * (t j)^k.val=0 := by
    have hj:=h j
    rw [conicEquation_pullback] at hj
    have he:(Finset.univ:Finset (Fin 5))={0,1,2,3,4}:=by decide
    rw [he]
    simpa [add_assoc] using hj
  have hc:=Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero ht hh
  intro l m
  rw [conicEquation_pullback,hc]
  simp

/-- Two physical conic gauges agree on the zero locus of the first if
five distinct affine first-parameter nodes lie on the second. -/
theorem conic_gauge_overlap_five
    (A B:(Fin 3→K)≃ₗ[K](Fin 3→K)) (t:Fin 5→K)
    (ht:Function.Injective t)
    (h:∀ j,conicEquation (B.symm (A (binaryQuadratic 1 (t j))))=0) :
    ∀ l m,conicEquation (B.symm (A (binaryQuadratic l m)))=0 :=
  conic_eq_zero_of_five (B.symm.toLinearMap.comp A.toLinearMap) t ht h

#print axioms conicEquation_pullback
#print axioms conicEquation_smul
#print axioms conicEquation_binary
#print axioms conic_eq_zero_of_five
#print axioms conic_gauge_overlap_five
end M3Integration
