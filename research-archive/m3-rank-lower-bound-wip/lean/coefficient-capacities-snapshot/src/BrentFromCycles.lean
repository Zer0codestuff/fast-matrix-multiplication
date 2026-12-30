import RestrictedConductor
open scoped BigOperators Matrix
namespace M3Foundation
open M3Native M3Conductor M3Pointcap
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
theorem MatrixTape.brentExact_of_cycleAC {T : MatrixTape K P Q S I}
    (h : ∀ A : Matrix Q P K,∀ C : Matrix P S K,
      (∑ i,(T.gamma C i*T.alpha A i) • T.V i)=A*C) : T.BrentExact := by
  classical
  intro p q q' s s' p'
  let A:=Matrix.vecMulVec (Pi.single q (1:K)) (Pi.single p 1)
  let C:=Matrix.vecMulVec (Pi.single p' (1:K)) (Pi.single s' 1)
  have he:=congrFun (congrFun (h A C) q') s
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at he
  have ha (i:I) : T.alpha A i=T.U i p q := by
    change (∑ z,∑ x,A z x*T.U i x z)=_
    simp [A,Matrix.vecMulVec_apply,Pi.single_apply,ite_mul,mul_ite]
  have hc (i:I) : T.gamma C i=T.W i s' p' := by
    simp [C,MatrixTape.gamma,Matrix.vecMulVec_apply,Pi.single_apply,ite_mul,mul_ite]
  have hh : (A*C) q' s=if p=p'∧q=q'∧s=s' then 1 else 0 := by
    simp [A,C,Matrix.mul_apply,Matrix.vecMulVec_apply,Pi.single_apply,ite_mul,mul_ite,eq_comm] <;> grind
  simp_rw [ha,hc,hh] at he
  convert he using 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem MatrixTape.brentExact_of_cycleCB {T : MatrixTape K P Q S I}
    (h : ∀ C:Matrix P S K,∀ B:Matrix S Q K,
      (∑ i,(T.beta B i*T.gamma C i) • T.U i)=C*B) : T.BrentExact := by
  have hr : T.rotate.rotate.BrentExact := by
    apply MatrixTape.brentExact_of_cycleAC
    intro C B
    exact h C B
  exact hr.rotate

#print axioms MatrixTape.brentExact_of_cycleAC
#print axioms MatrixTape.brentExact_of_cycleCB
end M3Foundation
