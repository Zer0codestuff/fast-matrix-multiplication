import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Homogeneous interpolation frame on the projective parameter
line, with a full-support coordinate vector for one further
distinct node. Allows infinity without any chart choice. -/
noncomputable section
namespace M3Integration
open Classical
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

def homogeneousCurveVector (d:Nat) (p:Fin 2→K):Fin (d+1)→K :=
  fun i=>p 0^(d-i.val)*p 1^i.val

theorem homogeneousCurveVector_smul (d:Nat) (a:K) (p:Fin 2→K):
    homogeneousCurveVector d (a • p)=a^d • homogeneousCurveVector d p := by
  funext i
  simp only [homogeneousCurveVector,Pi.smul_apply,smul_eq_mul,mul_pow]
  calc
    _=a^((d-i.val)+i.val)*(p 0^(d-i.val)*p 1^i.val):=by rw [pow_add];ring
    _=_:=by rw [show (d-i.val)+i.val=d from by omega]

theorem homogeneousCurveVector_map {F:Type*} [Field F] (e:K→+*F) (d:Nat) (p:Fin 2→K):
    homogeneousCurveVector d (fun i=>e (p i))=fun k=>e (homogeneousCurveVector d p k) := by
  funext k
  simp [homogeneousCurveVector,map_pow,map_mul]

def projectiveInterpolationMatrix (d:Nat) (p:Fin (d+1)→Fin 2→K):Matrix (Fin (d+1)) (Fin (d+1)) K:=
  fun i j=>homogeneousCurveVector d (p j) i

theorem projectiveInterpolationMatrix_det_ne_zero (d:Nat) (p:Fin (d+1)→Fin 2→K)
    (h:∀i j,i≠j→p i 0*p j 1-p i 1*p j 0≠0):
    (projectiveInterpolationMatrix d p).det≠0 := by
  have he:projectiveInterpolationMatrix d p=(Matrix.projVandermonde (fun i=>p i 1) (fun i=>p i 0)).transpose:=by
    ext i j
    simp [projectiveInterpolationMatrix,homogeneousCurveVector,Matrix.projVandermonde,Matrix.rectVandermonde,mul_comm]
  rw [he,Matrix.det_transpose,Matrix.det_projVandermonde]
  exact Finset.prod_ne_zero_iff.mpr (fun i hi=>Finset.prod_ne_zero_iff.mpr (fun j hj=>by
    simpa [mul_comm] using h i j (ne_of_lt (Finset.mem_Ioi.mp hj))))

theorem projectiveInterpolation_extra_full_support (d:Nat)
    (p:Fin (d+1)→Fin 2→K) (r:Fin 2→K)
    (h:∀i j,i≠j→p i 0*p j 1-p i 1*p j 0≠0)
    (hr:∀i,p i 0*r 1-p i 1*r 0≠0):
    ∃b:Fin (d+1)→K,(∀i,b i≠0)∧
      (projectiveInterpolationMatrix d p).mulVec b=homogeneousCurveVector d r := by
  let V:=projectiveInterpolationMatrix d p
  have hV:V.det≠0:=projectiveInterpolationMatrix_det_ne_zero d p h
  let b:=V⁻¹.mulVec (homogeneousCurveVector d r)
  have he:V.mulVec b=homogeneousCurveVector d r:=by
    rw [show b=V⁻¹.mulVec (homogeneousCurveVector d r) from rfl,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hV),Matrix.one_mulVec]
  refine ⟨b,?_,he⟩
  intro i hi
  let p':Fin (d+1)→Fin 2→K:=fun j=>if j=i then r else p j
  have hCross(j k:Fin (d+1))(hjk:j≠k):p' j 0*p' k 1-p' j 1*p' k 0≠0:=by
    by_cases hj:j=i
    · have hk:k≠i:=fun hk=>hjk (hj.trans hk.symm)
      simp only [p',hj,hk,if_true,if_false]
      have he:r 0*p k 1-r 1*p k 0=-(p k 0*r 1-p k 1*r 0):=by ring
      rw [he]
      exact neg_ne_zero.mpr (hr k)
    · by_cases hk:k=i
      · simpa [p',hj,hk] using hr j
      · simpa [p',hj,hk] using h j k hjk
  have hDet:=projectiveInterpolationMatrix_det_ne_zero d p' hCross
  have hUpdate:projectiveInterpolationMatrix d p'=V.updateCol i (V.mulVec b):=by
    ext j k
    by_cases hk:k=i
    · subst k
      simp [projectiveInterpolationMatrix,p',Matrix.updateCol_apply,he]
    · simp [projectiveInterpolationMatrix,p',V,Matrix.updateCol_apply,hk]
  rw [hUpdate] at hDet
  have hCol:V.mulVec b=fun k=>∑j,b j • V k j:=by
    funext k
    simp [Matrix.mulVec,dotProduct,smul_eq_mul,mul_comm]
  rw [hCol,Matrix.det_updateCol_sum,hi,zero_smul] at hDet
  exact hDet rfl

set_option pp.fullNames true
#print axioms homogeneousCurveVector_smul
#print axioms homogeneousCurveVector_map
#print axioms projectiveInterpolationMatrix_det_ne_zero
#print axioms projectiveInterpolation_extra_full_support
end M3Integration
