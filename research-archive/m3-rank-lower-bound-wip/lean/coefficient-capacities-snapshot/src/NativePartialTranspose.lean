import PartialNativeBounds
import RestrictedConductor
/-! Transposing the restricted native third-test tensor needs only its
exact CB identities, not an unrestricted Brent identity. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem nativeAC_of_CB {T : MatrixTape K P Q S I} (C:Matrix P S K)
    (h:nativeCBExact T C) (A:Matrix Q P K) :
    (∑ i,(T.gamma C i*T.alpha A i) • T.V i)=A*C := by
  apply tracePairLin_injective
  apply LinearMap.ext
  intro B
  have he:=congrArg (tracePairLin A) (h B)
  rw [map_sum] at he
  simp_rw [map_smul,smul_eq_mul] at he
  change (∑ i,T.beta B i*T.gamma C i*T.alpha A i)=_ at he
  change traceLinearMap (∑ i,(T.gamma C i*T.alpha A i) • T.V i) B=
    traceLinearMap (A*C) B
  rw [map_sum]
  simp_rw [map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  change (∑ i,T.gamma C i*T.alpha A i*tracePairLin (T.V i) B)=tracePairLin (A*C) B
  have hb (i:I) : tracePairLin (T.V i) B=T.beta B i := by
    change tracePairLin (T.V i) B=tracePairLin B (T.V i)
    rw [tracePairLin_trace,tracePairLin_trace,Matrix.trace_mul_comm]
  simp_rw [hb]
  have htrace : tracePairLin (A*C) B=tracePairLin A (C*B) := by
    rw [tracePairLin_trace,tracePairLin_trace,Matrix.mul_assoc]
  rw [htrace,← he]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem nativeCB_transpose {T : MatrixTape K P Q S I} (C:Matrix P S K)
    (h : nativeCBExact T C) : nativeCBExact T.reverse.rotate C.transpose := by
  intro B
  have he:=congrArg Matrix.transpose (nativeAC_of_CB C h B.transpose)
  simp only [Matrix.transpose_sum,Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_transpose] at he
  have hb (i:I) : T.reverse.rotate.beta B i=T.alpha B.transpose i := by
    change (∑ p,∑ q,B p q*T.U i p q)=(∑ q,∑ p,B p q*T.U i p q)
    rw [Finset.sum_comm]
  simp_rw [hb,transpose_gamma,mul_comm (T.alpha B.transpose _)]
  exact he

theorem nativeThirdExact_transpose {T : MatrixTape K P Q S I}
    {E : Submodule K (Matrix P S K)} (h:nativeThirdExact T E) :
    nativeThirdExact T.reverse.rotate (E.map (Matrix.transposeLinearEquiv P S K K).toLinearMap) := by
  rintro C ⟨C',hC,rfl⟩
  exact nativeCB_transpose C' (h C' hC)

theorem supported_partial_transpose {T : MatrixTape K P Q S I}
    {E : Submodule K (Matrix P S K)} {G:Finset I} (h:supported T G E) :
    supported T.reverse.rotate G (E.map (Matrix.transposeLinearEquiv P S K K).toLinearMap) := by
  rintro C ⟨C',hC,rfl⟩ i hi
  exact (transpose_gamma T C' i).trans (h C' hC i hi)

#print axioms nativeAC_of_CB
#print axioms nativeThirdExact_transpose
end M3Native
