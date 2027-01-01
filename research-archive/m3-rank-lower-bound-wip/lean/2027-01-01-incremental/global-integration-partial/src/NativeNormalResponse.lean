import NativeSandwich
import FrobNormalDual
import ConicWords
import HankelRankone

/-! Native normal response identity obtained by contracting the
literal sandwich identity with a physical test. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K P Q S I:Type*} [Field K] [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq Q]

theorem native_response_sum
    (T:MatrixTape K P Q S I) (hT:T.BrentExact) (C:Matrix P S K) (X:Matrix S P K) :
    ∑ i,T.gamma C i • (T.V i*X*T.U i)=tracePairLin C X • (1:Matrix Q Q K) := by
  classical
  ext r q
  have h:=congrArg (tracePairLin C) (native_sandwich T hT X q r)
  simp only [map_sum,map_smul,smul_eq_mul] at h
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  change ∑ i, T.gamma C i*(T.V i*X*T.U i) r q=tracePairLin C X*(if r=q then 1 else 0)
  have he:∑ i,T.gamma C i*(T.V i*X*T.U i) r q=
      ∑ i,(T.V i*X*T.U i) r q*tracePairLin C (T.W i) := by
    apply Finset.sum_congr rfl
    intro i _
    change T.gamma C i*_=_*T.gamma C i
    ring
  rw [he,h]
  by_cases heq:r=q
  · simp [heq]
  · simp [heq,Ne.symm heq]

variable [IsAlgClosed K]

theorem hankelNormal_quad_dot_zero (X:MatThree K) (hX:X∈frobNormalBank (hankelBank K)) (t:K) :
    dotProduct (affineQuad t) (X.mulVec (affineQuad t))=0 := by
  have ha:Matrix.vecMulVec (affineQuad t) (affineQuad t)∈hankelBank K := by
    rw [←binaryQuadratic_affine_eq]
    exact quadratic_dyad_hankel 1 t
  have h: frobToDual X (Matrix.vecMulVec (affineQuad t) (affineQuad t))=0:=
    (mem_frobNormalBank_iff _ _).mp hX _ ha
  rw [frobToDual_apply] at h
  simp only [dotProduct,Matrix.mulVec,Matrix.vecMulVec_apply,Finset.mul_sum] at h ⊢
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

#print axioms native_response_sum
#print axioms hankelNormal_quad_dot_zero
end M3Integration
