import SupportedTestSections

/-! Exact physical outer identity for each normalized target tester.
At physical index 2 the known terms other than its two owned solos
vanish. Those two coefficients are killed by normalization. Thus a
supported test is literally the sum of residual column–row dyads. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
variable {I:Type*} [Fintype I]

def betaOuter (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (p:Fin 3) (i:I):Mat3 K:=
  dyad ((T.W i).col p) ((T.U i).row p)

theorem beta_outer_identity {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h:T.BrentExact) (B:Mat3 K) (p:Fin 3):
    (∑ i:I,T.beta B i • betaOuter T p i)=B:=by
  classical
  ext s q
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,betaOuter,dyad,
    Matrix.col,Matrix.row,Matrix.vecMulVec_apply,Matrix.transpose_apply,MatrixTape.beta,MatrixTape.gamma,MatrixTape.rotate]
  calc
    _ = ∑ s':Fin 3,∑ q':Fin 3,B s' q'*
        (∑ i:I,T.U i p q*T.V i q' s'*T.W i s p):=by
      simp only [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      funext s'
      rw [Finset.sum_comm]
      congr 1
      funext q'
      congr 1
      funext i
      ring
    _ = _:=by
      have hNative (q' s':Fin 3):=h p q q' s' s p
      simp_rw [hNative]
      simp [mul_ite,ite_and,eq_comm]

theorem betaOuter_zero_of_col {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (i:I) (h:(T.W i).mulVec ![0,0,1]=0):betaOuter T 2 i=0:=by
  have he:(T.W i).col 2=0:=by
    funext j
    have hh:=congrFun h j
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Matrix.col] using hh
  simp [betaOuter,he,dyad]

theorem betaOuter_zero_of_row {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (i:I) (h:wRow T.rotate ![0,0,1] i=0):betaOuter T 2 i=0:=by
  have he:(T.U i).row 2=0:=by
    funext j
    have hh:=congrFun h j
    simpa [wRow,MatrixTape.rotate,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,Matrix.row] using hh
  simp [betaOuter,he,dyad]

namespace ExactTriangleChart
variable {K:Type*} [Field K] (D:ExactTriangleChart K)

theorem old_V_outer_zero (i:Fin 11) (hi:i≠7) (hj:i≠8):
    betaOuter (D.C.extend D.R) 2 (Sum.inl i)=0:=by
  fin_cases i
  · apply betaOuter_zero_of_col
    funext p;fin_cases p <;>simp [M3Foundation.TwoTriangle.Chart.extend,MatrixTape.rotate,
      M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,Matrix.mulVec,
      dotProduct,Fin.sum_univ_succ]
  · apply betaOuter_zero_of_col
    funext p;fin_cases p <;>simp [M3Foundation.TwoTriangle.Chart.extend,MatrixTape.rotate,
      M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,Matrix.mulVec,
      dotProduct,Fin.sum_univ_succ]
  · apply betaOuter_zero_of_col
    funext p;fin_cases p <;>simp [M3Foundation.TwoTriangle.Chart.extend,MatrixTape.rotate,
      M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,Matrix.mulVec,
      dotProduct,Fin.sum_univ_succ]
  · apply betaOuter_zero_of_col
    funext p;fin_cases p <;>simp [M3Foundation.TwoTriangle.Chart.extend,MatrixTape.rotate,
      M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,Matrix.mulVec,
      dotProduct,Fin.sum_univ_succ]
  · apply betaOuter_zero_of_row
    funext p;fin_cases p <;>simp [M3Foundation.TwoTriangle.Chart.extend,MatrixTape.rotate,
      M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,wRow,Matrix.vecMul,
      dotProduct,Fin.sum_univ_succ]
  · apply betaOuter_zero_of_col
    funext p;fin_cases p <;>simp [M3Foundation.TwoTriangle.Chart.extend,MatrixTape.rotate,
      M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,Matrix.mulVec,
      dotProduct,Fin.sum_univ_succ]
  · apply betaOuter_zero_of_col
    funext p;fin_cases p <;>simp [M3Foundation.TwoTriangle.Chart.extend,MatrixTape.rotate,
      M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,Matrix.mulVec,
      dotProduct,Fin.sum_univ_succ]
  · exact False.elim (hi rfl)
  · exact False.elim (hj rfl)
  · apply betaOuter_zero_of_row
    funext p;fin_cases p <;>simp [M3Foundation.TwoTriangle.Chart.extend,MatrixTape.rotate,
      M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,wRow,Matrix.vecMul,
      dotProduct,Fin.sum_univ_succ]
  · apply betaOuter_zero_of_row
    funext p;fin_cases p <;>simp [M3Foundation.TwoTriangle.Chart.extend,MatrixTape.rotate,
      M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,wRow,Matrix.vecMul,
      dotProduct,Fin.sum_univ_succ]

theorem normalized_V_outer_sum (B:D.normalV.normalSpace) (J:Finset (Fin 10))
    (hJ:D.normalV.normalMap B∈coordinateSupport J):
    B.val=∑ i∈J,D.R.beta B.val i • betaOuter D.R 2 i:=by
  classical
  have hs₀:D.normalV.s₀ B.val=0:=LinearMap.mem_ker.mp B.property.1
  have hs₁:D.normalV.s₁ B.val=0:=LinearMap.mem_ker.mp B.property.2
  change (D.C.extend D.R).beta B.val (Sum.inl 7)=0 at hs₀
  change (D.C.extend D.R).beta B.val (Sum.inl 8)=0 at hs₁
  have he:=beta_outer_identity D.exact B.val 2
  rw [Fintype.sum_sum_type] at he
  have hknown:(∑ i:Fin 11,(D.C.extend D.R).beta B.val (Sum.inl i) •
      betaOuter (D.C.extend D.R) 2 (Sum.inl i))=0:=by
    apply Finset.sum_eq_zero
    intro i hi
    by_cases h7:i=7
    · subst i;rw [hs₀,zero_smul]
    · by_cases h8:i=8
      · subst i;rw [hs₁,zero_smul]
      · rw [D.old_V_outer_zero i h7 h8,smul_zero]
  rw [hknown,zero_add] at he
  change (∑ i:Fin 10,D.R.beta B.val i • betaOuter D.R 2 i)=B.val at he
  calc
    _=∑ i:Fin 10,D.R.beta B.val i • betaOuter D.R 2 i:=he.symm
    _=∑ i∈J,D.R.beta B.val i • betaOuter D.R 2 i:=by
      symm
      apply Finset.sum_subset (Finset.subset_univ J)
      intro i hi hn
      have hzero: D.R.beta B.val i=0:=(coordinateSupport_iff J _).mp hJ i hn
      rw [hzero,zero_smul]

end ExactTriangleChart
#print axioms beta_outer_identity
#print axioms ExactTriangleChart.normalized_V_outer_sum
end M3TwoTriangle
