import ConicWords

import AffineQuadMDS
import HankelRankone

/-! Two distinct affine Veronese first columns have disjoint
nonzero images of their rank-one rowbanks modulo Hankel5.
Direct four-entry elimination, valid in every characteristic. -/
open scoped Matrix BigOperators
namespace M3Integration
open Module
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem hankel_distinct_fibre_difference (t u:K) (htu:t≠u) (r s:Fin 3→K)
    (h:Matrix.vecMulVec (affineQuad t) r-Matrix.vecMulVec (affineQuad u) s∈hankelBank K) :
    r=r 0 • affineQuad t ∧ s=s 0 • affineQuad u := by
  have h01:=h 0 1 1 0 (by decide)
  have h02:=h 0 2 2 0 (by decide)
  have h12:=h 1 2 2 1 (by decide)
  have h11:=h 0 2 1 1 (by decide)
  simp [Matrix.sub_apply,Matrix.vecMulVec_apply,affineQuad] at h01 h02 h12 h11
  have hx:(t-u)*(r 1-t*r 0)=0 := by linear_combination h02-h11-u*h01
  have hx0:r 1-t*r 0=0 := (mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr htu)
  have hs0:s 1-u*s 0=0 := by linear_combination hx0-h01
  have hy:(t-u)*(r 2-t^2*r 0)=0 := by
    linear_combination h12-u*h02+t^2*hx0-u^2*hs0
  have hy0:r 2-t^2*r 0=0 := (mul_eq_zero.mp hy).resolve_left (sub_ne_zero.mpr htu)
  have hs2:s 2-u^2*s 0=0 := by linear_combination hy0-h02
  constructor
  · funext i
    fin_cases i
    · simp [affineQuad,Pi.smul_apply,smul_eq_mul]
    · simp [affineQuad,Pi.smul_apply,smul_eq_mul];linear_combination hx0
    · simp [affineQuad,Pi.smul_apply,smul_eq_mul];linear_combination hy0
  · funext i
    fin_cases i
    · simp [affineQuad,Pi.smul_apply,smul_eq_mul]
    · simp [affineQuad,Pi.smul_apply,smul_eq_mul];linear_combination hs0
    · simp [affineQuad,Pi.smul_apply,smul_eq_mul];linear_combination hs2

theorem hankel_distinct_fibre_no_common_defect (t u:K) (htu:t≠u) (r s:Fin 3→K) (c:K)
    (h:Matrix.vecMulVec (affineQuad t) r-c • Matrix.vecMulVec (affineQuad u) s∈hankelBank K) :
    Matrix.vecMulVec (affineQuad t) r∈hankelBank K := by
  have he: c • Matrix.vecMulVec (affineQuad u) s=Matrix.vecMulVec (affineQuad u) (c • s) := by
    ext i j;simp [Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc]
  rw [he] at h
  have hr:=(hankel_distinct_fibre_difference t u htu r (c • s) h).1
  rw [hr]
  have he':Matrix.vecMulVec (affineQuad t) (r 0 • affineQuad t)=r 0 • Matrix.vecMulVec (affineQuad t) (affineQuad t) := by
    ext i j;simp [Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc]
  rw [he',←binaryQuadratic_affine_eq]
  exact (hankelBank K).smul_mem _ (quadratic_dyad_hankel 1 t)

#print axioms hankel_distinct_fibre_difference
#print axioms hankel_distinct_fibre_no_common_defect
end M3Integration
