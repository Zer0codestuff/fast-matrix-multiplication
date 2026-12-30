import BrentFromCycles
import NativeFourSupport
/-! Honest independent physical changes of basis on the two outer
matrix-multiplication dimensions. The full tape stays exact; gamma
coefficients of matched third tests are unchanged. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Native M3Conductor M3Pointcap
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
variable [DecidableEq P] [DecidableEq S]

def MatrixTape.gaugePS (T:MatrixTape K P Q S I)
    (L Li:Matrix P P K) (R Ri:Matrix S S K) : MatrixTape K P Q S I :=
  ⟨fun i=>L*T.U i,fun i=>T.V i*R,fun i=>Ri*T.W i*Li⟩

theorem MatrixTape.gaugePS_beta (T:MatrixTape K P Q S I)
    (L Li:Matrix P P K) (R Ri:Matrix S S K) (B:Matrix S Q K) (i:I) :
    (T.gaugePS L Li R Ri).beta B i=T.beta (R*B) i := by
  change Matrix.trace (B*(T.V i*R))=Matrix.trace ((R*B)*T.V i)
  rw [← Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc]

theorem MatrixTape.gaugePS_gamma (T:MatrixTape K P Q S I)
    (L Li:Matrix P P K) (R Ri:Matrix S S K) (C:Matrix P S K) (i:I) :
    (T.gaugePS L Li R Ri).gamma C i=T.gamma (Li*C*Ri) i := by
  change Matrix.trace (C*(Ri*T.W i*Li))=Matrix.trace ((Li*C*Ri)*T.W i)
  rw [← Matrix.mul_assoc,Matrix.trace_mul_comm]
  simp [Matrix.mul_assoc]

theorem MatrixTape.BrentExact.gaugePS {T:MatrixTape K P Q S I} (h:T.BrentExact)
    (L Li:Matrix P P K) (R Ri:Matrix S S K)
    (hL:L*Li=1) (hR:Ri*R=1) : (T.gaugePS L Li R Ri).BrentExact := by
  apply MatrixTape.brentExact_of_cycleCB
  intro C B
  simp_rw [T.gaugePS_beta,T.gaugePS_gamma]
  change (∑ i,(T.beta (R*B) i*T.gamma (Li*C*Ri) i) • (L*T.U i))=C*B
  have he := congrArg (fun M=>L*M) (h.mul_cycleCB (Li*C*Ri) (R*B))
  simp only [Matrix.mul_sum,Matrix.mul_smul] at he
  rw [he]
  calc
    L*((Li*C*Ri)*(R*B))=(L*Li)*C*(Ri*R)*B := by simp [Matrix.mul_assoc]
    _=C*B := by rw [hL,hR,Matrix.one_mul,Matrix.mul_one]

theorem MatrixTape.gaugePS_gamma_matched (T:MatrixTape K P Q S I)
    (L Li:Matrix P P K) (R Ri:Matrix S S K)
    (hL:Li*L=1) (hR:R*Ri=1) (C:Matrix P S K) (i:I) :
    (T.gaugePS L Li R Ri).gamma (L*C*R) i=T.gamma C i := by
  rw [T.gaugePS_gamma]
  congr 1
  calc
    Li*(L*C*R)*Ri=(Li*L)*C*(R*Ri) := by simp [Matrix.mul_assoc]
    _=C := by rw [hL,hR,Matrix.one_mul,Matrix.mul_one]

#print axioms MatrixTape.BrentExact.gaugePS
#print axioms MatrixTape.gaugePS_gamma_matched
end M3Foundation
