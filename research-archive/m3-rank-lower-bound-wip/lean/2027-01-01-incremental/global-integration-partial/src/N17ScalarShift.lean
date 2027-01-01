import FullSplitTwoFull
import SelectorRankOne
import HankelRankone

/-! Core linear algebra of the n17 two-column response family.
All statements are concrete rank/trace identities. No Segre incidence
or determinant-locus classification is required. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3PlaneFilter Module
variable {K:Type*} [Field K]

theorem matrix_three_rank_add_le (A B:MatThree K) : (A+B).rank≤A.rank+B.rank := by
  have h:=MMRank.matrix_rank_sum_le (fun i:Fin 2=>if i=0 then A else B)
  simpa [Fin.sum_univ_two] using h

theorem nonzero_scalar_identity_rank_three (t:K) (ht:t≠0) : (t • (1:MatThree K)).rank=3 := by
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ht),Matrix.rank_one,Fintype.card_fin]

theorem shift_rank_one_response_product
    (P:Matrix (Fin 3) (Fin 2) K) (L:Matrix (Fin 2) (Fin 3) K) (t:K) (ht:t≠0)
    (hr:(t • (1:MatThree K)-P*L).rank≤1) : P.rank=2 ∧ L.rank=2 ∧ L*P=t • (1:Matrix (Fin 2) (Fin 2) K) := by
  let A:=t • (1:MatThree K)-P*L
  have hAr:A.rank≤1:=hr
  have hsum:=matrix_three_rank_add_le A (P*L)
  have he:A+P*L=t • (1:MatThree K) := by simp [A]
  rw [he,nonzero_scalar_identity_rank_three t ht] at hsum
  have hPmax:P.rank≤2:=by simpa using Matrix.rank_le_card_width P
  have hLmax:L.rank≤2:=by simpa using Matrix.rank_le_card_height L
  have hPlo:=Matrix.rank_mul_le_left P L
  have hLlo:=Matrix.rank_mul_le_right P L
  have hPr:P.rank=2:=by omega
  have hLr:L.rank=2:=by omega
  have hPi:Function.Injective P.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have h:=P.mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin,hPr,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
    omega
  have hle:A.mulVecLin.ker≤P.mulVecLin.range := by
    intro x hx
    change A.mulVec x=0 at hx
    have hx':t • x=P.mulVec (L.mulVec x) := by
      change (t • (1:MatThree K)-P*L).mulVec x=0 at hx
      rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,←Matrix.mulVec_mulVec,sub_eq_zero] at hx
      exact hx
    refine ⟨t⁻¹ • L.mulVec x,?_⟩
    change P.mulVec (t⁻¹ • L.mulVec x)=x
    change P.mulVecLin (t⁻¹ • L.mulVec x)=x
    rw [map_smul]
    change t⁻¹ • P.mulVec (L.mulVec x)=x
    rw [←hx',smul_smul,inv_mul_cancel₀ ht,one_smul]
  have hdim:=A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
  have hEq:A.mulVecLin.ker=P.mulVecLin.range := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [Matrix.finrank_range_mulVecLin,hPr]
    omega
  have hAP:A*P=0 := by
    apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_zero]
    exact LinearMap.range_le_ker_iff.mp hEq.ge
  have hprod:P*(t • (1:Matrix (Fin 2) (Fin 2) K)-L*P)=0 := by
    calc
      P*(t • (1:Matrix (Fin 2) (Fin 2) K)-L*P)=A*P := by
        simp [A,Matrix.mul_sub,Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc]
      _=0:=hAP
  refine ⟨hPr,hLr,?_⟩
  have hz:t • (1:Matrix (Fin 2) (Fin 2) K)-L*P=0 := by
    apply Matrix.mulVecLin_injective
    apply LinearMap.ext
    intro x
    have h:=congrArg (fun M:Matrix (Fin 3) (Fin 2) K=>M.mulVec x) hprod
    rw [←Matrix.mulVec_mulVec,Matrix.zero_mulVec] at h
    apply hPi
    rw [Matrix.mulVecLin_zero,LinearMap.zero_apply,map_zero]
    exact h
  exact (sub_eq_zero.mp hz).symm

theorem rank_one_square_trace (A:MatThree K) (hA:A≠0) (hr:A.rank≤1) : A*A=A.trace • A := by
  obtain ⟨a,b,ha,hb,h⟩:=matrix_rank_one_outer A hA (by rw [Matrix.finrank_range_mulVecLin];exact hr)
  rw [h,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_vecMulVec]
  ext i j
  simp [Matrix.smul_apply,Matrix.vecMulVec_apply,dotProduct,op_smul_eq_mul,smul_eq_mul,mul_comm] <;> ring

theorem singular_scalar_rank_one_update_trace
    (A:MatThree K) (hr:A.rank≤1) (t:K) (ht:t≠0)
    (hd:(t • (1:MatThree K)-A).det=0) : t=A.trace := by
  obtain ⟨x,hx,hx0⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have he:A.mulVec x=t • x := by
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero] at hx0
    exact hx0.symm
  have hA:A≠0 := by
    intro h
    rw [h,Matrix.zero_mulVec] at he
    exact (smul_ne_zero ht hx) he.symm
  have hh:=congrArg (fun M:MatThree K=>M.mulVec x) (rank_one_square_trace A hA hr)
  rw [←Matrix.mulVec_mulVec,he,Matrix.smul_mulVec] at hh
  simp only [Matrix.mulVec_smul,he] at hh
  obtain ⟨i,hi⟩:=M3Pointcap.exists_nonzero_coord hx
  have e:=congrFun hh i
  simp only [Pi.smul_apply,smul_eq_mul] at e
  have hz:(t-A.trace)*t*x i=0:=by linear_combination e
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hi)).resolve_right ht)

set_option pp.fullNames true
#print axioms matrix_three_rank_add_le
#print axioms shift_rank_one_response_product
#print axioms singular_scalar_rank_one_update_trace
end M3Integration
