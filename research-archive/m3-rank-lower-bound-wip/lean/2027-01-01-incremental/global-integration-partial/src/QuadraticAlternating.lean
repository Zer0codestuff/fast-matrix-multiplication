import TangentWeightedDyads
import NoQuadraticProductSpan

/-! Alternating matrices are exactly those with zero quadratic
form over every field, including characteristic two. This
gives the native no-quadric kernel after any invertible gauge. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3NoConic
variable {K I:Type*} [Field K]

def symQuadCoeff (T:MatThree K) : Fin 6→K :=
  ![T 0 0,T 1 1,T 2 2,T 0 1+T 1 0,T 0 2+T 2 0,T 1 2+T 2 1]

theorem frob_square_quad (T:MatThree K) (v:Fin 3→K) :
    frobToDual T (Matrix.vecMulVec v v)=quad (symQuadCoeff T) v := by
  rw [frobToDual_apply_all]
  simp [quad,symQuadCoeff,Matrix.vecMulVec_apply,Fin.sum_univ_three]
  ring

theorem symQuadCoeff_zero_alternating (T:MatThree K) (h:symQuadCoeff T=0) :
    T∈alternatingThreeBank := by
  have h0:=congrFun h 0
  have h1:=congrFun h 1
  have h2:=congrFun h 2
  have h3:=congrFun h 3
  have h4:=congrFun h 4
  have h5:=congrFun h 5
  simp only [symQuadCoeff,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,Pi.zero_apply] at h0 h1 h2 h3 h4 h5
  refine ⟨![T 0 1,T 0 2,T 1 2],?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [alternatingThreeLin,h0,h1,h2]
  · exact (eq_neg_of_add_eq_zero_right h3).symm
  · exact (eq_neg_of_add_eq_zero_right h4).symm
  · exact (eq_neg_of_add_eq_zero_right h5).symm

theorem no_quadric_implies_alternating_kernel (a:I→Fin 3→K)
    (hNo:∀ c:Fin 6→K,(∀ i,quad c (a i)=0)→c=0) :
    ∀ T:MatThree K,(∀ i,frobToDual T (Matrix.vecMulVec (a i) (a i))=0)→T∈alternatingThreeBank := by
  intro T hT
  apply symQuadCoeff_zero_alternating
  apply hNo
  intro i
  rw [←frob_square_quad]
  exact hT i

theorem all_squares_zero_implies_alternating (T:MatThree K)
    (h:∀ v:Fin 3→K,frobToDual T (Matrix.vecMulVec v v)=0) : T∈alternatingThreeBank := by
  apply symQuadCoeff_zero_alternating
  let c:=symQuadCoeff T
  have hq(v:Fin 3→K):quad c v=0:=by rw [←frob_square_quad];exact h v
  have h0:=hq ![1,0,0]
  have h1:=hq ![0,1,0]
  have h2:=hq ![0,0,1]
  have h3:=hq ![1,1,0]
  have h4:=hq ![1,0,1]
  have h5:=hq ![0,1,1]
  simp [quad] at h0 h1 h2
  simp [quad,h0,h1,h2] at h3 h4 h5
  funext j
  fin_cases j <;> assumption

set_option pp.fullNames true
#print axioms frob_square_quad
#print axioms symQuadCoeff_zero_alternating
#print axioms no_quadric_implies_alternating_kernel
#print axioms all_squares_zero_implies_alternating
end M3Integration
