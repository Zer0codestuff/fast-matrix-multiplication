import NormalRankOneCoordinates
import NormalCommonRowChoice
/-! A rank-one normal with row in the span of selected independent
normal rows lies in the corresponding normal span, provided row
evaluation is injective. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K J:Type*} [Field K] [IsAlgClosed K] [Fintype J]

theorem normal_rankone_nonzero_weight
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (s:Fin 3→K)
    (hs:Function.Injective (normalRowEvaluation N s))
    (t r:Fin 3→K) (ht:t≠0) (hr:r≠0) (hN:Matrix.vecMulVec t r∈N):dotProduct s t≠0:=by
  intro hz
  let C:N:=⟨Matrix.vecMulVec t r,hN⟩
  have he:normalRowEvaluation N s C=0:=by
    change Matrix.vecMul s (Matrix.vecMulVec t r)=0
    rw [Matrix.vecMul_vecMulVec,hz,zero_smul]
  have hC:C=0:=hs (he.trans (map_zero (normalRowEvaluation N s)).symm)
  obtain ⟨i,hi⟩:=exists_nonzero_coord ht
  obtain ⟨j,hj⟩:=exists_nonzero_coord hr
  have hh:=congrFun (congrFun (congrArg Subtype.val hC) i) j
  exact mul_ne_zero hi hj hh

theorem normal_rankone_expand_of_row_span
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (s:Fin 3→K)
    (hs:Function.Injective (normalRowEvaluation N s))
    (t r:J→Fin 3→K) (ht:∀ j,t j≠0) (hr:∀ j,r j≠0)
    (hN:∀ j,Matrix.vecMulVec (t j) (r j)∈N)
    (a b:Fin 3→K) (ha:a≠0) (hb:b≠0) (hN':Matrix.vecMulVec a b∈N)
    (hSpan:b∈Submodule.span K (Set.range r)) :
    ∃ c:J→K,∑ j,c j • Matrix.vecMulVec (t j) (r j)=Matrix.vecMulVec a b := by
  classical
  obtain ⟨d,hd⟩:=(Submodule.mem_span_range_iff_exists_fun K).mp hSpan
  have hwt(j:J):dotProduct s (t j)≠0:=normal_rankone_nonzero_weight N s hs (t j) (r j) (ht j) (hr j) (hN j)
  let c:=fun j:J=>dotProduct s a*d j/dotProduct s (t j)
  let C:=fun j:J=>(⟨Matrix.vecMulVec (t j) (r j),hN j⟩:N)
  let E:N:=⟨Matrix.vecMulVec a b,hN'⟩
  have hEq:∑ j,c j • C j=E:=by
    apply hs
    rw [map_sum]
    simp only [map_smul]
    have he (j:J):normalRowEvaluation N s (C j)=dotProduct s (t j) • r j:=by
      change Matrix.vecMul s (Matrix.vecMulVec (t j) (r j))=_
      rw [Matrix.vecMul_vecMulVec]
    simp_rw [he,smul_smul]
    have hCoeff(j:J):c j*dotProduct s (t j)=dotProduct s a*d j:=div_mul_cancel₀ _ (hwt j)
    simp_rw [hCoeff,← smul_smul,← Finset.smul_sum,hd]
    change dotProduct s a • b=Matrix.vecMul s (Matrix.vecMulVec a b)
    rw [Matrix.vecMul_vecMulVec]
  refine ⟨c,?_⟩
  have hh:=congrArg N.subtype hEq
  rw [map_sum] at hh
  simp only [map_smul] at hh
  simpa only [C,E,Submodule.subtype_apply] using hh

#print axioms normal_rankone_nonzero_weight
#print axioms normal_rankone_expand_of_row_span
end M3Foundation
