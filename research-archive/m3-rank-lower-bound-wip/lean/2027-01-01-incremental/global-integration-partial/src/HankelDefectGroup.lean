import RestrictedSplitDefectOne
import HankelDistinctFibre
import NativeNormalResponse
import HankelNormalAvoidance

/-! Literal one-defect symmetric Hankel row geometry. The projection
fibre argument uses actual rows, not a generic projective rank claim. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {n:Nat}

theorem hankel_fibre_row (t:K) (r:Fin 3→K)
    (h:Matrix.vecMulVec (affineQuad t) r∈hankelBank K) : r=r 0 • affineQuad t := by
  have h1:=h 0 1 1 0 (by decide)
  have h2:=h 0 2 2 0 (by decide)
  simp [Matrix.vecMulVec_apply,affineQuad] at h1 h2
  funext i
  fin_cases i
  · simp [affineQuad,Pi.smul_apply,smul_eq_mul]
  · simp [affineQuad,Pi.smul_apply,smul_eq_mul];linear_combination h1
  · simp [affineQuad,Pi.smul_apply,smul_eq_mul];linear_combination h2

theorem hankel_bad_fibre_has_normal (t:K) (V:MatThree K) (q:Fin 3)
    (hbad:Matrix.vecMulVec (affineQuad t) (fun s=>V q s)∉hankelBank K) :
    ∃ X:MatThree K,X∈frobNormalBank (hankelBank K) ∧ V.mulVec (X.mulVec (affineQuad t))≠0 := by
  let C:=Matrix.vecMulVec (affineQuad t) (fun s=>V q s)
  have hn:C∉frobNormalBank (frobNormalBank (hankelBank K)):=by rw [frobNormalBank_double];exact hbad
  rw [mem_frobNormalBank_iff] at hn
  push_neg at hn
  obtain ⟨N,hN,hneq⟩:=hn
  refine ⟨N.transpose,hankelNormal_transpose_mem N hN,?_⟩
  intro hz
  apply hneq
  have h:=congrFun hz q
  rw [frobToDual_apply]
  change ∑ i:Fin 3,∑ j:Fin 3,affineQuad t i*V q j*N i j=0
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Pi.zero_apply,Finset.mul_sum] at h
  rw [Finset.sum_comm]
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem canonical_one_defect_group
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (ht:Function.Injective t)
    (j:I) (hj:w j≠0) (k:I→K)
    (q0:Fin 3) (hbad:Matrix.vecMulVec (affineQuad (t (g j))) (fun s=>T.V j q0 s)∉hankelBank K)
    (hProj:∀ i,w i≠0→∀ q:Fin 3,
      Matrix.vecMulVec (affineQuad (t (g i))) (fun s=>T.V i q s)-
      k i • Matrix.vecMulVec (affineQuad (t (g j))) (fun s=>T.V j q s)∈hankelBank K) :
    k j≠0 ∧ (∀ i,w i≠0→k i≠0→g i=g j) ∧
      ∃ c:I→Fin 3→K,∀ i,w i≠0→
        T.V i=Matrix.vecMulVec (c i) (affineQuad (t (g i)))+k i • T.V j := by
  have hkj:k j≠0 := by
    intro hk
    apply hbad
    simpa [hk] using hProj j hj q0
  have hsame(i:I)(hi:w i≠0)(hk:k i≠0):g i=g j := by
    by_contra hne
    have htu:t (g i)≠t (g j):=fun h=>hne (ht h)
    have hp:=hProj i hi q0
    have hmem:=hankel_distinct_fibre_no_common_defect _ _ htu _ _ (k i) hp
    have hdiff:= (hankelBank K).sub_mem hmem hp
    have hscale:k i • Matrix.vecMulVec (affineQuad (t (g j))) (fun s=>T.V j q0 s)∈hankelBank K := by
      convert hdiff using 1
      abel
    have h:= (hankelBank K).smul_mem (k i)⁻¹ hscale
    rw [smul_smul,inv_mul_cancel₀ hk,one_smul] at h
    exact hbad h
  refine ⟨hkj,hsame,?_⟩
  let c:I→Fin 3→K:=fun i q=>T.V i q 0-k i*T.V j q 0
  refine ⟨c,?_⟩
  intro i hi
  have hf(q:Fin 3):Matrix.vecMulVec (affineQuad (t (g i))) (fun s=>T.V i q s-k i*T.V j q s)∈hankelBank K := by
    by_cases hk:k i=0
    · simpa [hk] using hProj i hi q
    · have h:=hProj i hi q
      rw [←hsame i hi hk] at h
      convert h using 1
      ext p s
      simp [Matrix.vecMulVec_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
      ring
  ext q s
  have h:=congrFun (hankel_fibre_row _ _ (hf q)) s
  simp only [Pi.smul_apply,smul_eq_mul] at h
  simp only [Matrix.add_apply,Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul,c]
  linear_combination h

set_option pp.fullNames true
#print axioms hankel_fibre_row
#print axioms hankel_bad_fibre_has_normal
#print axioms canonical_one_defect_group
end M3Integration
