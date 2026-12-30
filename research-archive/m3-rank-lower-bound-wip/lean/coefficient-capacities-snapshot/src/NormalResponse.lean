import NormalLift
/-! Native response identity for an exact residual tape, retaining the
normal-complement error. No full-tape identity on the residual. -/
open scoped BigOperators Matrix
noncomputable section
namespace M3Foundation
open M3Native M3Conductor
variable {K P Q S I J : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [Fintype J] [DecidableEq J]

def NormalComplement.correction {N : Submodule K (Matrix Q S K)} (D : NormalComplement (J:=J) N)
    (C : Matrix P S K) (theta : Q→K) (j : J) : Matrix S P K→ₗ[K](Q→K) where
  toFun X := dotProduct (D.s j) theta • (((D.basis j).val*X*C).mulVec (D.a j))
  map_add' X Y := by simp [Matrix.mul_add,Matrix.add_mul,Matrix.add_mulVec,smul_add]
  map_smul' c X := by
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mulVec]
    exact smul_comm _ _ _

theorem NormalComplement.correction_outer {N : Submodule K (Matrix Q S K)}
    (D : NormalComplement (J:=J) N) (C : Matrix P S K) (theta : Q→K) (j : J)
    (a : S→K) (v : P→K) :
    D.correction C theta j (Matrix.vecMulVec a v)=
      (dotProduct (D.s j) theta*dotProduct (Matrix.vecMul v C) (D.a j)) •
        ((D.basis j).val.mulVec a) := by
  change dotProduct (D.s j) theta • (((D.basis j).val*Matrix.vecMulVec a v*C).mulVec (D.a j))=_
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMulVec_mulVec]
  rw [op_smul_eq_smul,smul_smul]

theorem NormalComplement.project_outer_eval {N : Submodule K (Matrix Q S K)}
    (D : NormalComplement (J:=J) N) (theta : Q→K) (r : S→K) (a : S→K) :
    (D.project (Matrix.vecMulVec theta r)).mulVec a=
      dotProduct r a • theta-
      ∑ j,(dotProduct (D.s j) theta*dotProduct r (D.a j)) • ((D.basis j).val.mulVec a) := by
  change (Matrix.vecMulVec theta r-∑ j,tracePairLin (D.test j) (Matrix.vecMulVec theta r) • (D.basis j).val).mulVec a=_
  simp_rw [Matrix.sub_mulVec,Matrix.sum_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,D.trace_outer]
  rw [op_smul_eq_smul]

theorem MatrixTape.RestrictedExact.normal_physicalQ_sum_gamma
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix Q S K)}
    (h : T.RestrictedExact (normalTests N)) (D : NormalComplement (J:=J) N)
    (eta : Q→K) (heta : ∀ j,dotProduct (D.s j) eta=0) (C : Matrix P S K) :
    let R:=T.liftNormal D
    (∑ i,R.gamma C i • R.physicalQ eta i)=physicalRankMap C eta := by
  classical
  dsimp only
  let R:=T.liftNormal D
  apply linearMap_ext_outer
  intro a v
  have he := congrArg (fun M : Matrix Q S K=>M.mulVec a)
    (h.liftNormal_cycleAC D (outerColumnLin eta v) C)
  simp only [Matrix.sum_mulVec,Matrix.smul_mulVec] at he
  have hm : ∀ i,R.alpha (outerColumnLin eta v) i=R.maskLin eta v i := fun _=>rfl
  change (∑ i,(R.gamma C i*R.alpha (outerColumnLin eta v) i) • (R.V i).mulVec a)=_ at he
  simp_rw [hm] at he
  change (∑ i,R.gamma C i • R.physicalQ eta i) (Matrix.vecMulVec a v)=physicalRankMap C eta (Matrix.vecMulVec a v)
  simp_rw [LinearMap.sum_apply,LinearMap.smul_apply,R.physicalQ_outer,smul_smul]
  rw [he,outerColumnLin_apply,Matrix.vecMulVec_mul,D.project_outer_eval]
  change _=tracePairLin C (Matrix.vecMulVec a v) • eta
  rw [tracePairLin_outer]
  simp [heta]

theorem MatrixTape.RestrictedExact.normal_physicalQ_sum_conductor
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix Q S K)}
    (h : T.RestrictedExact (normalTests N)) (D : NormalComplement (J:=J) N)
    (eta : Q→K) (heta : eta∉normalRankOneColumns N) (d : I→K)
    (C : (P→K)→Matrix P S K)
    (hC : ∀ u i,T.gamma (C u) i=T.maskLin eta u i*d i) (theta : Q→K) (u : P→K) :
    let R:=T.liftNormal D
    (∑ i,(d i*R.alpha (outerColumnLin theta u) i) • R.physicalQ eta i)=
      physicalRankMap (C u) theta-∑ j,D.correction (C u) theta j := by
  classical
  dsimp only
  let R:=T.liftNormal D
  apply linearMap_ext_outer
  intro a v
  have he := congrArg (fun M : Matrix Q S K=>M.mulVec a)
    (h.liftNormal_cycleAC D (outerColumnLin theta u) (C v))
  simp only [Matrix.sum_mulVec,Matrix.smul_mulVec] at he
  have hCR : ∀ v i,R.gamma (C v) i=R.maskLin eta v i*d i := hC
  change (∑ i,(R.gamma (C v) i*R.alpha (outerColumnLin theta u) i) • (R.V i).mulVec a)=_ at he
  simp_rw [hCR] at he
  change (∑ i,(d i*R.alpha (outerColumnLin theta u) i) • R.physicalQ eta i) (Matrix.vecMulVec a v)=
    (physicalRankMap (C u) theta-∑ j,D.correction (C u) theta j) (Matrix.vecMulVec a v)
  simp_rw [LinearMap.sum_apply,LinearMap.smul_apply,R.physicalQ_outer,smul_smul]
  have hs : (∑ i,(d i*R.alpha (outerColumnLin theta u) i*R.maskLin eta v i) • (R.V i).mulVec a)=
    ∑ i,(R.maskLin eta v i*d i*R.alpha (outerColumnLin theta u) i) • (R.V i).mulVec a := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    ring
  rw [hs,he,outerColumnLin_apply,Matrix.vecMulVec_mul,D.project_outer_eval,
    h.conductor_reciprocity eta heta d C hC]
  simp only [LinearMap.sub_apply,LinearMap.sum_apply,D.correction_outer]
  change _=tracePairLin (C u) (Matrix.vecMulVec a v) • theta-_
  rw [tracePairLin_outer]

#print axioms NormalComplement.project_outer_eval
#print axioms MatrixTape.RestrictedExact.normal_physicalQ_sum_gamma
#print axioms MatrixTape.RestrictedExact.normal_physicalQ_sum_conductor
end M3Foundation
