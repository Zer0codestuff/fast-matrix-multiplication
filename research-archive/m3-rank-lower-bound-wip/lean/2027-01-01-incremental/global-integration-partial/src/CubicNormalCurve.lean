import FrobNormalDual
import QuadraticPolynomial
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Algebra.Polynomial.Degree.Operations

/-! A rank-one normal curve along a physical line cannot have
an everywhere invertible response matrix. The leading cubic
normal gives a nonzero degree-six determinant coefficient. -/
noncomputable section
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module Polynomial
variable {K:Type*} [Field K] [IsAlgClosed K]

def cubicPoly (a b c d:K):Polynomial K:=quadraticPoly a b c+C d*X^3

theorem cubicPoly_degree_le (a b c d:K):(cubicPoly a b c d).natDegree≤3 := by
  unfold cubicPoly
  exact natDegree_add_le_of_degree_le ((quadraticPoly_degree_le _ _ _).trans (by decide)) (natDegree_C_mul_X_pow_le _ _)

theorem cubicPoly_coeff_three (a b c d:K):(cubicPoly a b c d).coeff 3=d := by
  simp [cubicPoly,quadraticPoly,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X]

theorem cubic_matrix_det_root (A B C₀ D:Matrix (Fin 2) (Fin 2) K) (hD:D.det≠0) :
    ∃ t:K,(A+t • B+t^2 • C₀+t^3 • D).det=0 := by
  let M:Matrix (Fin 2) (Fin 2) (Polynomial K):=fun i j=>cubicPoly (A i j) (B i j) (C₀ i j) (D i j)
  have hdeg(i j:Fin 2):(M i j).natDegree≤3:=cubicPoly_degree_le _ _ _ _
  have hcoef(i j:Fin 2):(M i j).coeff 3=D i j:=cubicPoly_coeff_three _ _ _ _
  have hdet:M.det.coeff 6=D.det := by
    rw [Matrix.det_fin_two,Matrix.det_fin_two,Polynomial.coeff_sub]
    change (M 0 0*M 1 1).coeff (3+3)-(M 0 1*M 1 0).coeff (3+3)=_
    rw [coeff_mul_add_eq_of_natDegree_le (hdeg _ _) (hdeg _ _),
      coeff_mul_add_eq_of_natDegree_le (hdeg _ _) (hdeg _ _),hcoef,hcoef,hcoef,hcoef]
  have hpos:M.det.degree≠0 := by
    intro h
    have hh: (6:WithBot Nat)≤M.det.degree:=Polynomial.le_degree_of_ne_zero (show M.det.coeff 6≠0 by rw [hdet];exact hD)
    rw [h] at hh
    exact (by decide:¬(6:WithBot Nat)≤0) hh
  obtain ⟨t,ht⟩:=IsAlgClosed.exists_root M.det hpos
  refine ⟨t,?_⟩
  change (Polynomial.evalRingHom t) M.det=0 at ht
  rw [(Polynomial.evalRingHom t).map_det] at ht
  convert ht using 1
  congr 1
  ext i j
  change _=(M i j).eval t
  simp [M,cubicPoly,quadraticPoly,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem cross_cubic_normal_expansion
    (C D:MatThree K) (x y:Fin 3→K) (t:K) :
    let u:=crossProduct (C.mulVec x) (D.mulVec x)
    let v:=crossProduct (C.mulVec x) (D.mulVec y)+crossProduct (C.mulVec y) (D.mulVec x)
    let w:=crossProduct (C.mulVec y) (D.mulVec y)
    Matrix.vecMulVec (crossProduct (C.mulVec (x+t • y)) (D.mulVec (x+t • y))) (x+t • y)=
      Matrix.vecMulVec u x + t • (Matrix.vecMulVec v x+Matrix.vecMulVec u y) +
        t^2 • (Matrix.vecMulVec w x+Matrix.vecMulVec v y)+t^3 • Matrix.vecMulVec w y := by
  dsimp only
  rw [Matrix.mulVec_add,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul]
  have hcross:crossProduct (C.mulVec x+t • C.mulVec y) (D.mulVec x+t • D.mulVec y)=
      crossProduct (C.mulVec x) (D.mulVec x)+
        t • (crossProduct (C.mulVec x) (D.mulVec y)+crossProduct (C.mulVec y) (D.mulVec x))+
        t^2 • crossProduct (C.mulVec y) (D.mulVec y) := by
    funext i
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hcross]
  ext i j
  simp only [Matrix.vecMulVec_apply,Matrix.add_apply,Matrix.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem cubic_normal_line_forbidden
    (E:Submodule K (MatThree K))
    (F:MatThree K→ₗ[K] Matrix (Fin 2) (Fin 2) K) (hF:normalDetGuard (frobNormalBank E) F)
    (C D:MatThree K) (x y:Fin 3→K)
    (hy:y≠0) (hxy:∀ t:K,x+t • y≠0)
    (hpair:∀ z:Fin 3→K,z=y ∨ (∃ t:K,z=x+t • y)→
      LinearIndependent K (![C.mulVec z,D.mulVec z]:Fin 2→Fin 3→K))
    (hnormal:∀ z:Fin 3→K,z=y ∨ (∃ t:K,z=x+t • y)→
      Matrix.vecMulVec (crossProduct (C.mulVec z) (D.mulVec z)) z∈frobNormalBank E) : False := by
  let u:=crossProduct (C.mulVec x) (D.mulVec x)
  let v:=crossProduct (C.mulVec x) (D.mulVec y)+crossProduct (C.mulVec y) (D.mulVec x)
  let w:=crossProduct (C.mulVec y) (D.mulVec y)
  have hw:w≠0:=crossProduct_ne_zero_iff_linearIndependent.mpr (hpair y (Or.inl rfl))
  have hlast:(F (Matrix.vecMulVec w y)).det≠0:=hF w y hw hy (hnormal y (Or.inl rfl))
  obtain ⟨t,ht⟩:=cubic_matrix_det_root (F (Matrix.vecMulVec u x))
      (F (Matrix.vecMulVec v x+Matrix.vecMulVec u y)) (F (Matrix.vecMulVec w x+Matrix.vecMulVec v y))
      (F (Matrix.vecMulVec w y)) hlast
  have hz:=hxy t
  have hcross:crossProduct (C.mulVec (x+t • y)) (D.mulVec (x+t • y))≠0:=
    crossProduct_ne_zero_iff_linearIndependent.mpr (hpair _ (Or.inr ⟨t,rfl⟩))
  apply hF _ _ hcross hz (hnormal _ (Or.inr ⟨t,rfl⟩))
  rw [cross_cubic_normal_expansion]
  simp only [map_add,map_smul]
  simpa [u,v,w,map_add,map_smul] using ht

#print axioms cubic_matrix_det_root
#print axioms cubic_normal_line_forbidden
end M3Integration
