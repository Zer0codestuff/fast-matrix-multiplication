import HankelNormalAvoidance

import NativeNormalResponse
import NativeConicMomentGauge

/-! One projecting Hankel row-defect group: native normal response
forces the literal relation among weighted first inner vectors.
Correcting the common row defect preserves the five native tests. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {n:Nat}

theorem canonical_conic_defect_relation
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact)
    (g:I→Fin n) (w k:I→K) (t:Fin n→K) (b c:I→Fin 3→K)
    (j0:Fin n) (Vstar:MatThree K)
    (hU:∀ i,w i≠0→T.U i=Matrix.vecMulVec (affineQuad (t (g i))) (b i))
    (hV:∀ i,w i≠0→T.V i=Matrix.vecMulVec (c i) (affineQuad (t (g i)))+k i • Vstar)
    (hk:∀ i,w i≠0→k i≠0→g i=j0)
    (C:MatThree K) (hC:C∈hankelBank K) (hword:T.gamma C=w)
    (X:MatThree K) (hX:X∈frobNormalBank (hankelBank K))
    (hstar:Vstar.mulVec (X.mulVec (affineQuad (t j0)))≠0) :
    ∑ i,(w i*k i) • b i=0 := by
  classical
  let v:=Vstar.mulVec (X.mulVec (affineQuad (t j0)))
  have htr:tracePairLin C X=0 := by
    have hh:= (mem_frobNormalBank_iff _ _).mp hX C hC
    rw [frobToDual_apply] at hh
    -- X is a normal in the transpose-stable canonical Hankel space.
    have ht:= (mem_frobNormalBank_iff _ _).mp (hankelNormal_transpose_mem X hX) C hC
    rw [frobToDual_apply] at ht
    simp only [tracePairLin,Matrix.transpose_apply] at ht ⊢
    simpa [mul_comm] using ht
  have hsum:=native_response_sum T hT C X
  rw [hword,htr,zero_smul] at hsum
  have hmat:∑ i,w i • (T.V i*X*T.U i)=Matrix.vecMulVec v (∑ i,(w i*k i) • b i) := by
    ext p q
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,Finset.sum_apply,Pi.smul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hw:w i=0
    · simp [hw]
    · rw [hU _ hw,hV _ hw,Matrix.add_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul]
      have hz:Matrix.vecMulVec (c i) (affineQuad (t (g i)))*X*Matrix.vecMulVec (affineQuad (t (g i))) (b i)=0 := by
        rw [Matrix.mul_assoc,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul_vecMulVec,hankelNormal_quad_dot_zero X hX]
        simp
      rw [hz,zero_add]
      by_cases hki:k i=0
      · simp [hki]
      · rw [hk i hw hki,Matrix.mul_assoc,Matrix.mul_vecMulVec,Matrix.mul_vecMulVec]
        simp [v,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
        ring
  rw [hmat] at hsum
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hstar
  funext q
  have h:=congrFun (congrFun hsum p) q
  change v p*(∑ i,(w i*k i) • b i) q=0 at h
  exact (mul_eq_zero.mp h).resolve_left hp

noncomputable def correctedConicTape
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (c:I→Fin 3→K) : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I := by
  classical
  exact ⟨T.U,fun i=>if w i≠0 then Matrix.vecMulVec (c i) (affineQuad (t (g i))) else T.V i,T.W⟩

theorem corrected_conic_native_tests
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact)
    (g:I→Fin n) (w k:I→K) (t:Fin n→K) (b c:I→Fin 3→K)
    (j0:Fin n) (Vstar:MatThree K)
    (hU:∀ i,w i≠0→T.U i=Matrix.vecMulVec (affineQuad (t (g i))) (b i))
    (hV:∀ i,w i≠0→T.V i=Matrix.vecMulVec (c i) (affineQuad (t (g i)))+k i • Vstar)
    (hk:∀ i,w i≠0→k i≠0→g i=j0)
    (hrel:∑ i,(w i*k i) • b i=0)
    (C:Fin 5→MatThree K) (hC:∀ p,T.gamma (C p)=conicWord g w t p) :
    ∀ p,nativeCB (correctedConicTape T g w t c) (C p) ((correctedConicTape T g w t c).gamma (C p)) := by
  classical
  let T':=correctedConicTape T g w t c
  intro p B
  have hh:=hT.mul_cycleCB (C p) B
  let betaStar:K:=tracePairLin B Vstar
  have hbeta(i:I)(hi:w i≠0):T.beta B i=T'.beta B i+k i*betaStar := by
    change tracePairLin B (T.V i)=tracePairLin B (if w i≠0 then Matrix.vecMulVec (c i) (affineQuad (t (g i))) else T.V i)+k i*betaStar
    rw [hV i hi,if_pos hi,map_add,map_smul]
    rfl
  ext r q
  have he:=congrFun (congrFun hh r) q
  rw [hC] at he
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,conicWord] at he
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  change (∑ i,(T'.beta B i*T.gamma (C p) i)*T.U i r q)=_
  rw [hC]
  change (∑ i,(T'.beta B i*(w i*t (g i)^p.val))*T.U i r q)=_
  rw [←he]
  have hcorr:∑ i,T'.beta B i*(w i*t (g i)^p.val)*T.U i r q=
        (∑ i,T.beta B i*(w i*t (g i)^p.val)*T.U i r q)-
          ((betaStar*t j0^p.val*affineQuad (t j0) r)*(∑ i,w i*k i*b i q)) := by
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hw:w i=0
    · simp [hw]
    · rw [hbeta i hw]
      by_cases hk0:k i=0
      · simp [hk0]
      · rw [hU i hw,hk i hw hk0]
        simp only [Matrix.vecMulVec_apply]
        ring
  rw [hcorr]
  have h:=congrFun hrel q
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h
  rw [h,mul_zero,sub_zero]

#print axioms canonical_conic_defect_relation
#print axioms corrected_conic_native_tests
end M3Integration
