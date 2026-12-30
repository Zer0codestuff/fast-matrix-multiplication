import NormalLift
import BrentFromCycles
/-! Completing a restricted tape by three native terms per rank-one
dual normal complement. This is a genuine full Brent identity. -/
open scoped BigOperators Matrix
set_option maxHeartbeats 800000
set_option maxRecDepth 1000
namespace M3Foundation
open M3Native M3Conductor M3Pointcap
variable {K P Q S I J : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [Fintype J] [DecidableEq J]

noncomputable def MatrixTape.completeNormal {N : Submodule K (Matrix Q S K)} (T : MatrixTape K P Q S I)
    (D : NormalComplement (J:=J) N) : MatrixTape K P Q S (Sum I (J×P)) := by
  classical
  exact ⟨Sum.elim T.U (fun jp=>Matrix.vecMulVec (Pi.single jp.2 1) (D.s jp.1)),
    Sum.elim (fun i=>D.project (T.V i)) (fun jp=>(D.basis jp.1).val),
    Sum.elim T.W (fun jp=>Matrix.vecMulVec (D.a jp.1) (Pi.single jp.2 1))⟩

theorem MatrixTape.completeNormal_U_inl {N : Submodule K (Matrix Q S K)} (T : MatrixTape K P Q S I)
    (D : NormalComplement (J:=J) N) (i:I) : (T.completeNormal D).U (Sum.inl i)=T.U i := rfl

theorem MatrixTape.RestrictedExact.completeNormal {T : MatrixTape K P Q S I}
    {N : Submodule K (Matrix Q S K)} (h : T.RestrictedExact (normalTests N))
    (D : NormalComplement (J:=J) N) : (T.completeNormal D).BrentExact := by
  classical
  apply MatrixTape.brentExact_of_cycleAC
  intro A C
  let R:=T.liftNormal D
  have hres:=h.liftNormal_cycleAC D A C
  rw [Fintype.sum_sum_type]
  change (∑ i,(R.gamma C i*R.alpha A i) • R.V i)+
    (∑ jp:J×P,((T.completeNormal D).gamma C (Sum.inr jp)*
      (T.completeNormal D).alpha A (Sum.inr jp)) • (D.basis jp.1).val)=A*C
  rw [hres]
  have hg (j:J) (p:P) : (T.completeNormal D).gamma C (Sum.inr (j,p))=C.mulVec (D.a j) p := by
    change (∑ x,∑ s,C x s*(D.a j s*(Pi.single (M:=fun _ : P=>K) p (1:K)) x))=_
    simp [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite]
  have ha (j:J) (p:P) : (T.completeNormal D).alpha A (Sum.inr (j,p))=(Matrix.vecMul (D.s j) A) p := by
    change (∑ q,∑ x,A q x*((Pi.single (M:=fun _ : P=>K) p (1:K)) x*D.s j q))=_
    simp [Matrix.vecMul,dotProduct,Pi.single_apply,mul_ite,ite_mul,mul_comm]
  rw [Fintype.sum_prod_type]
  simp_rw [hg,ha,← Finset.sum_smul]
  have hc (j:J) : (∑ p,C.mulVec (D.a j) p*(Matrix.vecMul (D.s j) A) p)=tracePairLin (D.test j) (A*C) := by
    change dotProduct (C.mulVec (D.a j)) (Matrix.vecMul (D.s j) A)=_
    rw [dotProduct_comm,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec]
    have htrace : tracePairLin (D.test j) (A*C)=traceLinearMap (A*C) (D.test j) := by
      change Matrix.trace (D.test j*(A*C))=Matrix.trace ((A*C)*D.test j)
      exact Matrix.trace_mul_comm _ _
    rw [htrace]
    exact (trace_outer_normal (A*C) (D.a j) (D.s j)).symm
  simp_rw [hc]
  change A*C-(∑ j,tracePairLin (D.test j) (A*C) • (D.basis j).val)+
    ∑ j,tracePairLin (D.test j) (A*C) • (D.basis j).val=A*C
  exact sub_add_cancel _ _

#print axioms MatrixTape.brentExact_of_cycleAC
#print axioms MatrixTape.RestrictedExact.completeNormal
end M3Foundation
