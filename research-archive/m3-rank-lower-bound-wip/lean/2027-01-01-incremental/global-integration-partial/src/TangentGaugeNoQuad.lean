import TangentPhysicalGauge
import TangentNativeSandwich

/-! Quadratic-kernel and exact common-row table transport under the
physical gauge. These do not require a smoothness or separability
hypothesis. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3NoConic
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

theorem frob_square_gauge (N P:MatThree K) (x:Fin 3→K) :
    frobToDual (P.transpose*N*P) (Matrix.vecMulVec x x)=
      frobToDual N (Matrix.vecMulVec (P.mulVec x) (P.mulVec x)) := by
  rw [frob_outer_mulVec,frob_outer_mulVec,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec,dotProduct_comm]

theorem tangent_gauge_quadric_kernel
    (a b:I→Fin 3→K) (P Pinv:MatThree K) (hP:Pinv*P=1)
    (lambda:I→K) (hrel:∀ i,Pinv.mulVec (a i)=lambda i • b i)
    (hNo:∀ c:Fin 6→K,(∀ i,quad c (a i)=0)→c=0) :
    ∀ N:MatThree K,(∀ i,frobToDual N (Matrix.vecMulVec (b i) (b i))=0)→
        N∈alternatingThreeBank := by
  intro N hN
  let Q:=Pinv.transpose*N*Pinv
  have hQ:∀ i,frobToDual Q (Matrix.vecMulVec (a i) (a i))=0:=by
    intro i
    change frobToDual (Pinv.transpose*N*Pinv) (Matrix.vecMulVec (a i) (a i))=0
    rw [frob_square_gauge,hrel,Matrix.smul_vecMulVec,Matrix.vecMulVec_smul,map_smul,map_smul,hN,smul_zero,smul_zero]
  have hAlt:=no_quadric_implies_alternating_kernel a hNo Q hQ
  apply all_squares_zero_implies_alternating
  intro x
  have hh:=alternatingThree_square_zero Q hAlt (P.mulVec x)
  change frobToDual (Pinv.transpose*N*Pinv) (Matrix.vecMulVec (P.mulVec x) (P.mulVec x))=0 at hh
  rw [frob_square_gauge,Matrix.mulVec_mulVec,hP,Matrix.one_mulVec] at hh
  exact hh

theorem commonRow_native_table
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (eta f:Fin 3→K) (L:MatThree K) (z:I→K)
    (hB:∀ u i,T.beta (Matrix.vecMulVec (L.mulVec u) f) i=T.maskLin eta u i*z i) :
    ∀ i,L.transpose.mulVec ((T.V i).transpose.mulVec f)=z i • ((T.U i).mulVec eta) := by
  intro i
  funext p
  have hh:=hB (Pi.single p 1) i
  rw [beta_probe_outer,T.maskLin_dot,single_dotProduct,one_mul] at hh
  have hdot:dotProduct (L.mulVec (Pi.single p (1:K))) ((T.V i).transpose.mulVec f)=
      dotProduct (Pi.single p (1:K)) (L.transpose.mulVec ((T.V i).transpose.mulVec f)) := by
    rw [dotProduct_comm]
    exact (Matrix.dotProduct_transpose_mulVec L _ _).symm
  rw [hdot,single_dotProduct,one_mul] at hh
  change _=z i*((T.U i).mulVec eta p)
  rw [mul_comm]
  exact hh

theorem commonRow_gauged_symmetry (L Pinv C:MatThree K)
    (hP:Pinv*L.transpose=1) (hSym:(C*L).transpose=C*L) :
    (Pinv*C).transpose=Pinv*C := by
  have hPt:L*Pinv.transpose=1:=by
    have hh:=congrArg Matrix.transpose hP
    simpa [Matrix.transpose_mul] using hh
  rw [Matrix.transpose_mul] at hSym ⊢
  have hh:=congrArg (fun M:MatThree K=>Pinv*M*Pinv.transpose) hSym
  have ha:Pinv*(L.transpose*C.transpose)*Pinv.transpose=C.transpose*Pinv.transpose:=by
    rw [←Matrix.mul_assoc,hP,Matrix.one_mul]
  have hb:Pinv*(C*L)*Pinv.transpose=Pinv*C:=by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,hPt,Matrix.mul_one]
  rwa [ha,hb] at hh

theorem commonRow_scaled_relation (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (eta f:Fin 3→K) (L Pinv:MatThree K) (hP:Pinv*L.transpose=1)
    (z:I→K) (hz:∀ i,z i≠0)
    (hB:∀ u i,T.beta (Matrix.vecMulVec (L.mulVec u) f) i=T.maskLin eta u i*z i) :
    ∀ i,Pinv.mulVec ((T.U i).mulVec eta)=(z i)⁻¹ • ((T.V i).transpose.mulVec f) := by
  intro i
  have hh:=congrArg (fun x:Fin 3→K=>Pinv.mulVec x) (commonRow_native_table T eta f L z hB i)
  rw [Matrix.mulVec_mulVec,hP,Matrix.one_mulVec,Matrix.mulVec_smul] at hh
  rw [hh,smul_smul,inv_mul_cancel₀ (hz i),one_smul]

set_option pp.fullNames true
#print axioms frob_square_gauge
#print axioms tangent_gauge_quadric_kernel
#print axioms commonRow_native_table
#print axioms commonRow_gauged_symmetry
#print axioms commonRow_scaled_relation
end M3Integration
