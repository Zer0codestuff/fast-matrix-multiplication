import HankelSpan
import NativePhysicalGauge
import NativeHankelZeroDefect16

/-! Physical transport of the matched first/row conic to the canonical
Hankel chart. This is a true Brent gauge, not an arbitrary vector-space
change on the individual matrix coefficient banks. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def gaugeMatrix (A:(Fin 3→K)≃ₗ[K](Fin 3→K)) : MatThree K:=A.toLinearMap.toMatrix'

theorem gaugeMatrix_mulVec (A:(Fin 3→K)≃ₗ[K](Fin 3→K)) (x:Fin 3→K) :
    (gaugeMatrix A).mulVec x=A x := LinearMap.toMatrix'_mulVec A.toLinearMap x

theorem gaugeMatrix_inverse (A:(Fin 3→K)≃ₗ[K](Fin 3→K)) :
    gaugeMatrix A*gaugeMatrix A.symm=1 := by
  apply Matrix.mulVecLin_injective
  apply LinearMap.ext
  intro x
  change (gaugeMatrix A*gaugeMatrix A.symm).mulVec x=(1:MatThree K).mulVec x
  rw [←Matrix.mulVec_mulVec,gaugeMatrix_mulVec,gaugeMatrix_mulVec,A.apply_symm_apply,Matrix.one_mulVec]

theorem dyadGauge_eq_matrix_mul (A B:(Fin 3→K)≃ₗ[K](Fin 3→K)) (C:MatThree K) :
    dyadGauge A B C=gaugeMatrix A*C*(gaugeMatrix B).transpose := by
  have hC:gaugeCols A C=gaugeMatrix A*C := by
    ext p q
    have hh:=congrFun (gaugeMatrix_mulVec A (fun j=>C j q)) p
    exact hh.symm
  change gaugeRows B (gaugeCols A C)=_
  rw [hC]
  change (gaugeCols B (gaugeMatrix A*C).transpose).transpose=_
  have he:gaugeCols B (gaugeMatrix A*C).transpose=gaugeMatrix B*(gaugeMatrix A*C).transpose := by
    ext p q
    have hh:=congrFun (gaugeMatrix_mulVec B (fun j=>(gaugeMatrix A*C).transpose j q)) p
    exact hh.symm
  rw [he,Matrix.transpose_mul,Matrix.transpose_transpose]

theorem fixed_conic_bank_eq
    (E:Submodule K (MatThree K)) (he:Module.finrank K E=5)
    (A B:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (h:∀ t:K,Matrix.vecMulVec (A (binaryQuadratic 1 t)) (B (binaryQuadratic 1 t))∈E) :
    E=(hankelBank K).map (dyadGauge A B).toLinearMap := by
  let t:Fin 5→K:=fun j=>Infinite.natEmbedding K j.val
  have ht:Function.Injective t:=fun i j he=>Fin.ext ((Infinite.natEmbedding K).injective he)
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rw [←five_quadratic_dyads_span t ht,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    rw [LinearEquiv.coe_coe,dyadGauge_outer]
    exact h (t j)
  · rw [LinearEquiv.finrank_map_eq,hankelBank_finrank,he]

def matchedHankelTape (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (A B:(Fin 3→K)≃ₗ[K](Fin 3→K)) : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I :=
  T.gaugePS (gaugeMatrix A.symm) (gaugeMatrix A) (gaugeMatrix B.symm).transpose (gaugeMatrix B).transpose

theorem matchedHankelTape_exact (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact)
    (A B:(Fin 3→K)≃ₗ[K](Fin 3→K)) : (matchedHankelTape T A B).BrentExact := by
  apply hT.gaugePS
  · exact gaugeMatrix_inverse A.symm
  · have hB:gaugeMatrix B.symm*gaugeMatrix B=1:=by simpa using gaugeMatrix_inverse B.symm
    rw [←Matrix.transpose_mul,hB,Matrix.transpose_one]

theorem matchedHankelTape_gamma
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (A B:(Fin 3→K)≃ₗ[K](Fin 3→K)) (C:MatThree K) (i:I) :
    (matchedHankelTape T A B).gamma C i=T.gamma (dyadGauge A B C) i := by
  rw [dyadGauge_eq_matrix_mul]
  exact T.gaugePS_gamma _ _ _ _ C i

theorem gauge_fixed_zero_defect16_impossible
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact) (hi:Fintype.card I=21)
    (G:Finset I) (hG:G.card=16) (E:Submodule K (MatThree K))
    (hE:supported T G E)
    (A B:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hBank:E=(hankelBank K).map (dyadGauge A B).toLinearMap)
    (t:I→K) (b c:I→Fin 3→K)
    (hU:∀ i∈G,T.U i=Matrix.vecMulVec (A (binaryQuadratic 1 (t i))) (b i))
    (hV:∀ i∈G,T.V i=Matrix.vecMulVec (c i) (B (binaryQuadratic 1 (t i)))) : False := by
  let T':=matchedHankelTape T A B
  refine native_hankel_zeroDefect16_impossible T' (matchedHankelTape_exact T hT A B) hi G hG ?_
    (fun i=>binaryQuadratic 1 (t i)) b c ?_ ?_ ?_
  · intro C hC i hiG
    rw [matchedHankelTape_gamma]
    apply hE _ _ i hiG
    rw [hBank]
    exact ⟨C,hC,rfl⟩
  · intro i hiG
    change gaugeMatrix A.symm*T.U i=_
    rw [hU i hiG,Matrix.mul_vecMulVec,gaugeMatrix_mulVec,A.symm_apply_apply]
  · intro i hiG
    change T.V i*(gaugeMatrix B.symm).transpose=_
    rw [hV i hiG,Matrix.vecMulVec_mul,Matrix.vecMul_transpose,gaugeMatrix_mulVec,B.symm_apply_apply]
  · intro i _
    exact quadratic_dyad_hankel 1 (t i)

set_option pp.fullNames true
#print axioms fixed_conic_bank_eq
#print axioms matchedHankelTape_exact
#print axioms matchedHankelTape_gamma
#print axioms gauge_fixed_zero_defect16_impossible
end M3Integration
