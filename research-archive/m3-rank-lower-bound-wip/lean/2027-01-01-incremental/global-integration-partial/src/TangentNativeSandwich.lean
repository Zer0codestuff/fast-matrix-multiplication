import TangentWeightedDyads
import NativeNormalResponse

/-! Native projected dyads and a fixed physical gauge. These
identities use only the exact tape and are valid over any field. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor

variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

theorem beta_probe_outer
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (u f:Fin 3→K) (i:I) :
    T.beta (Matrix.vecMulVec u f) i=dotProduct u ((T.V i).transpose.mulVec f) := by
  simp only [MatrixTape.beta,MatrixTape.rotate,MatrixTape.gamma,Matrix.vecMulVec_apply,
    dotProduct,Matrix.mulVec,Matrix.transpose_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem native_weighted_dyad
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (C:MatThree K) (theta f:Fin 3→K) :
    weightedDyad (T.gamma C) 1 (fun i=>(T.U i).mulVec theta)
      (fun i=>(T.V i).transpose.mulVec f)=dotProduct f theta • C := by
  ext p s
  let B:=Matrix.vecMulVec (Pi.single s (1:K)) f
  have hh:=congrArg (fun M:MatThree K=>M.mulVec theta p) (h.mul_cycleCB C B)
  simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
  have hB(i:I):T.beta B i=(T.V i).transpose.mulVec f s:=by
    rw [show B=Matrix.vecMulVec (Pi.single s (1:K)) f from rfl,beta_probe_outer,single_dotProduct,one_mul]
  rw [←Matrix.mulVec_mulVec,show B.mulVec theta=dotProduct f theta • Pi.single s (1:K) from by
    rw [show B=Matrix.vecMulVec (Pi.single s (1:K)) f from rfl,Matrix.vecMulVec_mulVec]
    rw [op_smul_eq_smul]]
    at hh
  simp only [hB,Matrix.mulVec_smul,Matrix.mulVec_single_one,Pi.smul_apply,smul_eq_mul,Matrix.col] at hh
  simp only [weightedDyad,Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,
    smul_eq_mul,Pi.one_apply,mul_one]
  change (∑ i,T.gamma C i*((T.U i).mulVec theta p*((T.V i).transpose.mulVec f s)))=dotProduct f theta*C p s
  change (∑ i,((T.V i).transpose.mulVec f s*T.gamma C i)*(T.U i).mulVec theta p)=dotProduct f theta*C p s at hh
  rw [←hh]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem weightedDyad_left_mul (P:MatThree K) (g w:I→K) (a b:I→Fin 3→K) :
    weightedDyad g w (fun i=>P.mulVec (a i)) b=P*weightedDyad g w a b := by
  rw [weightedDyad,weightedDyad,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_smul,Matrix.mul_vecMulVec]

theorem native_gauged_weighted_dyad
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (P Pinv:MatThree K) (hP:Pinv*P=1)
    (C:MatThree K) (theta f:Fin 3→K) :
    weightedDyad (T.gamma (P*C)) 1 (fun i=>Pinv.mulVec ((T.U i).mulVec theta))
      (fun i=>(T.V i).transpose.mulVec f)=dotProduct f theta • C := by
  rw [weightedDyad_left_mul,native_weighted_dyad T h,Matrix.mul_smul,←Matrix.mul_assoc,hP,Matrix.one_mul]

theorem weightedDyad_scale_first (g w:I→K) (a b:I→Fin 3→K) :
    weightedDyad g 1 (fun i=>w i • a i) b=weightedDyad g w a b := by
  rw [weightedDyad,weightedDyad]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_vecMulVec,smul_smul]
  simp

set_option pp.fullNames true
#print axioms beta_probe_outer
#print axioms native_weighted_dyad
#print axioms native_gauged_weighted_dyad
#print axioms weightedDyad_scale_first
end M3Integration
