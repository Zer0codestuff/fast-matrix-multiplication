import AdjugateEntryForm
import HinvHomogeneousCurveSubstitution

/-! Literal linear matrix families, with homogeneous determinant
and adjugate polynomials. Matrix evaluation commutes with the
adjugate, including all positive characteristics. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial
open scoped Matrix BigOperators
variable {F I J X:Type*} [Field F] [Fintype X]

def linearMatrixPolynomial (M:(X→F)→ₗ[F]Matrix I J F):
    Matrix I J (MvPolynomial X F):=
  fun p q=>∑ i:X,C (M (Pi.single i 1) p q)*MvPolynomial.X i

theorem linearMatrixPolynomial_homogeneous (M:(X→F)→ₗ[F]Matrix I J F) (p:I) (q:J):
    (linearMatrixPolynomial M p q).IsHomogeneous 1 := by
  change _∈homogeneousSubmodule X F 1
  apply Submodule.sum_mem
  intro i hi
  exact (isHomogeneous_X F i).C_mul _

theorem linearMatrixPolynomial_eval (M:(X→F)→ₗ[F]Matrix I J F) (x:X→F):
    (linearMatrixPolynomial M).map (eval x)=M x := by
  have hx:(∑ i:X,x i • Pi.single i (1:F))=x:=by
    classical
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  ext p q
  change eval x (linearMatrixPolynomial M p q)=M x p q
  conv_rhs=>rw [←hx,map_sum]
  simp [linearMatrixPolynomial,map_sum,map_mul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]

theorem matrixPolynomial_adjugate_homogeneous
    (M:Matrix (Fin 3) (Fin 3) (MvPolynomial X F))
    (hM:∀i j,(M i j).IsHomogeneous 1) (p q:Fin 3):
    (M.adjugate p q).IsHomogeneous 2 := by
  obtain ⟨a,b,c,d,e,f,g,h,he⟩:=adjugate_entry_difference M p q
  rw [he]
  exact ((hM a b).mul (hM c d)).sub ((hM e f).mul (hM g h))

theorem matrixPolynomial_det_homogeneous
    (M:Matrix (Fin 3) (Fin 3) (MvPolynomial X F))
    (hM:∀i j,(M i j).IsHomogeneous 1):M.det.IsHomogeneous 3 := by
  rw [Matrix.det_fin_three]
  have h1:=((hM 0 0).mul (hM 1 1)).mul (hM 2 2)
  have h2:=((hM 0 0).mul (hM 1 2)).mul (hM 2 1)
  have h3:=((hM 0 1).mul (hM 1 0)).mul (hM 2 2)
  have h4:=((hM 0 1).mul (hM 1 2)).mul (hM 2 0)
  have h5:=((hM 0 2).mul (hM 1 0)).mul (hM 2 1)
  have h6:=((hM 0 2).mul (hM 1 1)).mul (hM 2 0)
  exact ((((h1.sub h2).sub h3).add h4).add h5).sub h6

theorem matrixPolynomial_det_two_homogeneous
    (M:Matrix (Fin 2) (Fin 2) (MvPolynomial X F))
    (hM:∀i j,(M i j).IsHomogeneous 1):M.det.IsHomogeneous 2 := by
  rw [Matrix.det_fin_two]
  exact ((hM 0 0).mul (hM 1 1)).sub ((hM 0 1).mul (hM 1 0))

theorem matrixPolynomial_eval_adjugate
    (M:Matrix (Fin 3) (Fin 3) (MvPolynomial X F)) (x:X→F):
    M.adjugate.map (eval x)=(M.map (eval x)).adjugate := by
  exact RingHom.map_adjugate (eval x) M

set_option pp.fullNames true
#print axioms linearMatrixPolynomial_homogeneous
#print axioms linearMatrixPolynomial_eval
#print axioms matrixPolynomial_adjugate_homogeneous
#print axioms matrixPolynomial_det_homogeneous
#print axioms matrixPolynomial_det_two_homogeneous
#print axioms matrixPolynomial_eval_adjugate
end M3Integration
