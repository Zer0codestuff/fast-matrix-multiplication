import SmoothConicNoLine
import VandermondeMoments
import QuadraticAlternating

/-! Five affine conic samples characterize *every* quadratic
functional, not merely a similarly parameterized conic. The proof
uses a degree-four Vandermonde matrix and is valid over any field. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3NoConic
variable {K:Type*} [Field K]

def affineConicQuadCoefficients (c:Fin 6→K):Fin 5→K:=![c 0,c 3,c 1+c 4,c 5,c 2]

theorem quad_affine_conic_power (c:Fin 6→K) (t:K) :
    quad c (affineQuad t)=∑ j:Fin 5,affineConicQuadCoefficients c j*t^j.val := by
  have hu:(Finset.univ:Finset (Fin 5))={0,1,2,3,4}:=by decide
  rw [hu]
  simp [quad,affineQuad,affineConicQuadCoefficients]
  ring

theorem five_affine_quadric_is_conic (c:Fin 6→K) (t:Fin 5→K) (ht:Function.Injective t)
    (h:∀ j,quad c (affineQuad (t j))=0) :
    ∀ x:Fin 3→K,quad c x=(-c 1)*conicEquation x := by
  have hh(j:Fin 5):∑ k:Fin 5,affineConicQuadCoefficients c k*(t j)^k.val=0:=by
    rw [←quad_affine_conic_power];exact h j
  have hc:=Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero ht hh
  have h0:c 0=0:=by have hh:=congrFun hc 0;simpa [affineConicQuadCoefficients] using hh
  have h3:c 3=0:=by have hh:=congrFun hc 1;simpa [affineConicQuadCoefficients] using hh
  have h14:c 1+c 4=0:=by have hh:=congrFun hc 2;simpa [affineConicQuadCoefficients] using hh
  have h5:c 5=0:=by have hh:=congrFun hc 3;simpa [affineConicQuadCoefficients] using hh
  have h2:c 2=0:=by have hh:=congrFun hc 4;simpa [affineConicQuadCoefficients] using hh
  have h4:c 4= -c 1:=eq_neg_of_add_eq_zero_right h14
  intro x
  simp [quad,conicEquation,h0,h2,h3,h4,h5]
  ring

theorem quadratic_identically_zero_coeff (c:Fin 6→K) (h:∀ x:Fin 3→K,quad c x=0) : c=0 := by
  have h0:=h ![1,0,0]
  have h1:=h ![0,1,0]
  have h2:=h ![0,0,1]
  have h3:=h ![1,1,0]
  have h4:=h ![1,0,1]
  have h5:=h ![0,1,1]
  simp [quad] at h0 h1 h2
  simp [quad,h0,h1,h2] at h3 h4 h5
  funext j
  fin_cases j <;> assumption

def quadUpperMatrix (c:Fin 6→K):MatThree K:=![![c 0,c 3,c 4],![0,c 1,c 5],![0,0,c 2]]

theorem symQuadCoeff_upper (c:Fin 6→K):symQuadCoeff (quadUpperMatrix c)=c := by
  funext j
  fin_cases j <;> simp [symQuadCoeff,quadUpperMatrix]

theorem quadUpperMatrix_eval (c:Fin 6→K) (x:Fin 3→K) :
    frobToDual (quadUpperMatrix c) (Matrix.vecMulVec x x)=quad c x := by
  rw [frob_square_quad,symQuadCoeff_upper]

theorem pullback_quadratic_by_matrix (c:Fin 6→K) (A:MatThree K) (x:Fin 3→K):
    quad (symQuadCoeff (A.transpose*quadUpperMatrix c*A)) x=quad c (A.mulVec x) := by
  rw [←frob_square_quad,frob_square_gauge,quadUpperMatrix_eval]

set_option pp.fullNames true
#print axioms quad_affine_conic_power
#print axioms five_affine_quadric_is_conic
#print axioms quadratic_identically_zero_coeff
#print axioms quadUpperMatrix_eval
#print axioms pullback_quadratic_by_matrix
end M3Integration
