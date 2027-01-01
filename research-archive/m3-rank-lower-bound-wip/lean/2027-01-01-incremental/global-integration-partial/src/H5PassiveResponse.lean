import HinvAdjugateKernelCross
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Independent scalar-response generators have rank two on the
last two complement columns. At an exceptional evaluation node,
its first column is nonzero and the matrix has rank exactly two.
The response must be passive; the adjugate numerator has no
basepoint there. Works in every characteristic. -/
noncomputable section
namespace M3Integration
open Classical
open scoped Matrix BigOperators
variable {F:Type*} [Field F]

def responseComplement (P:Matrix (Fin 2) (Fin 3) F):Matrix (Fin 2) (Fin 2) F:=
  fun p q=>P p ⟨q.val+1,by omega⟩

theorem response_complement_ker (P:Matrix (Fin 2) (Fin 3) F)
    (hP:∀i,P i 0=0) (hDet:(responseComplement P).det≠0)
    (y:Fin 3→F) (hy:P.mulVec y=0):y 1=0∧y 2=0 := by
  let z:Fin 2→F:=![y 1,y 2]
  have hz:(responseComplement P).mulVec z=0:=by
    funext p
    have hh:=congrFun hy p
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,hP] at hh
    simpa [responseComplement,Matrix.mulVec,dotProduct,Fin.sum_univ_two,z] using hh
  have hz0:z=0:=by
    by_contra hn
    exact hDet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨z,hn,hz⟩)
  exact ⟨congrFun hz0 0,congrFun hz0 1⟩

theorem response_joint_ker_zero (E:Matrix (Fin 3) (Fin 3) F)
    (P:Matrix (Fin 2) (Fin 3) F) (hE:E.col 0≠0)
    (hP:∀i,P i 0=0) (hDet:(responseComplement P).det≠0)
    (y:Fin 3→F) (hy:E.mulVec y=0) (hy':P.mulVec y=0):y=0 := by
  obtain ⟨h1,h2⟩:=response_complement_ker P hP hDet y hy'
  obtain ⟨j,hj⟩:∃j,(E.col 0) j≠0:=by
    by_contra hn
    push Not at hn
    exact hE (funext hn)
  have h0:y 0=0:=by
    have hh:=congrFun hy j
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,h1,h2] at hh
    exact hh.resolve_left hj
  funext j
  fin_cases j <;> assumption

theorem exceptional_scalar_response_passive (E:Matrix (Fin 3) (Fin 3) F)
    (P B:Matrix (Fin 2) (Fin 3) F) (hE:E.col 0≠0)
    (hP:∀i,P i 0=0) (hDet:(responseComplement P).det≠0)
    (hSing:E.det=0) (x:F) (he:B*E=x • P):x=0 := by
  by_contra hx
  obtain ⟨y,hy0,hy⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hSing
  have hh:=congrArg (fun M:Matrix (Fin 2) (Fin 3) F=>M.mulVec y) he
  rw [←Matrix.mulVec_mulVec,hy,Matrix.mulVec_zero,Matrix.smul_mulVec] at hh
  exact hy0 (response_joint_ker_zero E P hE hP hDet y hy ((smul_eq_zero.mp hh.symm).resolve_left hx))

theorem scalar_response_adjugate_nonzero (E:Matrix (Fin 3) (Fin 3) F)
    (P:Matrix (Fin 2) (Fin 3) F) (hE:E.col 0≠0)
    (hP:∀i,P i 0=0) (hDet:(responseComplement P).det≠0)
    (hAdj:E.adjugate≠0):P*E.adjugate≠0 := by
  intro hz
  by_cases hd:E.det=0
  · have hh:E*E.adjugate=0:=by rw [Matrix.mul_adjugate,hd,zero_smul]
    apply hAdj
    ext p q
    have he:E.mulVec (E.adjugate.col q)=0:=by
      rw [←Matrix.col_mul_eq_mulVec_col,hh]
      rfl
    have hp:P.mulVec (E.adjugate.col q)=0:=by
      rw [←Matrix.col_mul_eq_mulVec_col,hz]
      rfl
    exact congrFun (response_joint_ker_zero E P hE hP hDet _ he hp) p
  · have hh:=congrArg (fun M:Matrix (Fin 2) (Fin 3) F=>M*E) hz
    rw [Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.zero_mul] at hh
    have hp:P=0:=(smul_eq_zero.mp hh).resolve_left hd
    apply hDet
    rw [hp]
    have he:responseComplement (0:Matrix (Fin 2) (Fin 3) F)=0:=by ext i j;rfl
    rw [he,Matrix.det_zero]

set_option pp.fullNames true
#print axioms response_complement_ker
#print axioms response_joint_ker_zero
#print axioms exceptional_scalar_response_passive
#print axioms scalar_response_adjugate_nonzero
end M3Integration
