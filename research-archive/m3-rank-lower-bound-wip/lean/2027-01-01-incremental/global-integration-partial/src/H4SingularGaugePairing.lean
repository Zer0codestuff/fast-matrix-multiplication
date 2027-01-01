import H4NormalCoordinates
import H4SingularProbe
import HankelTwoGaugeTangent

/-! All chain normals annihilate in the same physical probe.
Express arbitrary normalized Hankel normal as their linear
combination. This generic identity is independent of the
fraction-field machinery used in the terminal derivative. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {F I:Type*} [Field F] [Fintype I] [DecidableEq I]

theorem two_gauge_frob_pairing (U V G H N:MatThree F) (eta f:Fin 3→F):
    frobToDual N (Matrix.vecMulVec (G.mulVec (U.mulVec eta))
      (H.transpose.mulVec (V.transpose.mulVec f)))=
      dotProduct f ((V*(H*N.transpose*G)*U).mulVec eta) := by
  rw [frob_outer_mulVec,
    dotProduct_comm (H.transpose.mulVec (V.transpose.mulVec f)),
    Matrix.dotProduct_transpose_mulVec H,
    dotProduct_comm (V.transpose.mulVec f),
    Matrix.dotProduct_transpose_mulVec V,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  simp only [Matrix.mul_assoc]

theorem physical_chain_annihilates_all_normals
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I)
    (eta f:Fin 3→F) (r:Fin 7→Fin 3→F) (G:MatThree F) (c0 c1 c2:Fin 3→F)
    (hKill:∀i k j,dotProduct f ((T.V i*chainNormal r G c0 c1 c2 k j*T.U i).mulVec eta)=0):
    ∀i,∀N:MatThree F,N∈frobNormalBank (hankelBank F)→
      frobToDual N (Matrix.vecMulVec (G.mulVec ((T.U i).mulVec eta))
        ((chainRightGauge c0 c1 c2).transpose.mulVec ((T.V i).transpose.mulVec f)))=0 := by
  intro i N hN
  obtain ⟨z,hz⟩:=chain_normal_spans_matched r G c0 c1 c2 N hN
  rw [two_gauge_frob_pairing,hz,Matrix.mul_sum,Matrix.sum_mul]
  simp_rw [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.sum_mulVec,Matrix.smul_mulVec,
    dotProduct_sum,dotProduct_smul,hKill,smul_zero]
  simp

set_option pp.fullNames true
#print axioms two_gauge_frob_pairing
#print axioms physical_chain_annihilates_all_normals
end M3Integration
