import H5NormalFrame
import HinvCoordinateChart

/-! Polynomial coefficient matrix of the H5 three-column
evaluation chart. First column linear, other two quadratic.
The top coefficient of the first column is deliberately zero;
the separate infinity evaluation uses its degree-one coefficient. -/
noncomputable section
namespace M3Integration
open Classical Module Polynomial
open scoped Matrix BigOperators
variable {F:Type*} [Field F]

def h5EvaluationCoeff {r:Fin 7→Fin 3→F} (D:H5RawFrame r) (k:Fin 3):MatThree F:=
  fun q j=>![![shortRow r 0 D.x,shortRow r 1 D.x,0] k q,
    D.Q 0 (k,q),D.Q 1 (k,q)] j

theorem h5_eval_coeff_sum {r:Fin 7→Fin 3→F} (D:H5RawFrame r) (t:F):
    (∑k:Fin 3,t^k.val • h5EvaluationCoeff D k)=h5EvaluationMatrix D t := by
  ext q j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  fin_cases j
  · change (∑k:Fin 3,t^k.val*(![shortRow r 0 D.x,shortRow r 1 D.x,0] k q))=
      h5LeadVector D t q
    simp [Fin.sum_univ_three,h5LeadVector,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  · change (∑k:Fin 3,t^k.val*D.Q 0 (k,q))=evalLong t (D.Q 0) q
    simp [Fin.sum_univ_three,evalLong] <;> ring
  · change (∑k:Fin 3,t^k.val*D.Q 1 (k,q))=evalLong t (D.Q 1) q
    simp [Fin.sum_univ_three,evalLong] <;> ring

def h5EvaluationPolynomial {r:Fin 7→Fin 3→F} (D:H5RawFrame r):Matrix (Fin 3) (Fin 3) F[X]:=
  fun p q=>∑k:Fin 3,X^k.val*C (h5EvaluationCoeff D k p q)

theorem h5_eval_polynomial_eval {r:Fin 7→Fin 3→F} (D:H5RawFrame r) (t:F):
    (h5EvaluationPolynomial D).map (Polynomial.evalRingHom t)=h5EvaluationMatrix D t := by
  ext p q
  change (∑k:Fin 3,X^k.val*C (h5EvaluationCoeff D k p q)).eval t=h5EvaluationMatrix D t p q
  change (Polynomial.evalRingHom t) (∑k:Fin 3,X^k.val*C (h5EvaluationCoeff D k p q))=_
  simp only [map_sum,map_mul,map_pow,Polynomial.coe_evalRingHom,Polynomial.eval_X,Polynomial.eval_C]
  simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using congrFun (congrFun (h5_eval_coeff_sum D t) p) q

theorem h5_eval_polynomial_det_nonzero {r:Fin 7→Fin 3→F} (D:H5RawFrame r)
    (t:F) (h:(h5EvaluationMatrix D t).rank=3):(h5EvaluationPolynomial D).det≠0 := by
  intro hz
  have he:=congrArg (Polynomial.evalRingHom t) hz
  rw [RingHom.map_det,map_zero] at he
  change ((h5EvaluationPolynomial D).map (Polynomial.evalRingHom t)).det=0 at he
  rw [h5_eval_polynomial_eval] at he
  obtain ⟨v,hv,hv0⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr he
  let A:=h5EvaluationMatrix D t
  have hd:=A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,h,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  have hk:A.mulVecLin.ker=⊥:=Submodule.finrank_eq_zero.mp (by omega)
  exact hv ((LinearMap.ker_eq_bot.mp hk) (show A.mulVecLin v=A.mulVecLin 0 by rw [map_zero];exact hv0))

set_option pp.fullNames true
#print axioms h5_eval_coeff_sum
#print axioms h5_eval_polynomial_eval
#print axioms h5_eval_polynomial_det_nonzero
end M3Integration
