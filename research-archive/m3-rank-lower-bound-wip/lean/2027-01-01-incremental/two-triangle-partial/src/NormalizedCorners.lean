import GroupPlaneCoordinates

/-! Transport the certified raw chart corner identities to the actual
normalized coefficient tester. All physical contractions are literal;
the two auxiliary annihilators are chosen homogeneously. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
variable {I:Type*} [Fintype I]

theorem raw_beta_eq (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (B:Mat3 K) (i:I):
    M3Foundation.TwoTriangle.beta B (T.V i)=T.beta B i:=by
  simp only [M3Foundation.TwoTriangle.beta,M3Foundation.TwoTriangle.ev,Matrix.transpose_apply,
    Fintype.sum_prod_type,MatrixTape.beta,MatrixTape.gamma,MatrixTape.rotate]
  exact Finset.sum_comm

def cornerD:Mat3 K:=!![1,0,0;-1,0,0;0,0,1]

theorem cornerD_eq (i j:Fin 3):
    (cornerD:Mat3 K) i j=(if i=j then 1 else 0)-M3Foundation.TwoTriangle.e1 i*M3Foundation.TwoTriangle.hh j:=by
  fin_cases i <;>fin_cases j <;>simp [cornerD,M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.hh]

theorem exists_col_probe (θ:Fin 2→K) (hθ:θ≠0):
    ∃ell:Vec3 K,ell 1=0∧dotProduct ell ![θ 0,0,θ 1]=1:=by
  by_cases h:θ 0=0
  · have h1:θ 1≠0:=by
      intro he;apply hθ;funext i;fin_cases i <;>assumption
    refine ⟨![0,0,(θ 1)⁻¹],rfl,?_⟩
    simp [dotProduct,Fin.sum_univ_succ,h1]
  · refine ⟨![(θ 0)⁻¹,0,0],rfl,?_⟩
    simp [dotProduct,Fin.sum_univ_succ,h]

theorem exists_row_probe (η:Fin 2→K) (hη:η≠0):
    ∃q:Vec3 K,q 0+q 1=0∧dotProduct (![0,-η 0,η 1]:Vec3 K) q=1:=by
  by_cases h:η 1=0
  · have h0:η 0≠0:=by
      intro he;apply hη;funext i;fin_cases i <;>assumption
    refine ⟨![(η 0)⁻¹,-(η 0)⁻¹,0],by simp,?_⟩
    simp [dotProduct,Fin.sum_univ_succ,h0]
  · refine ⟨![0,0,(η 1)⁻¹],by simp,?_⟩
    simp [dotProduct,Fin.sum_univ_succ,h]

theorem plane_col_probe (θ η:Fin 2→K) (z:Fin 4→K) (ell:Vec3 K)
    (h0:ell 1=0) (h1:dotProduct ell ![θ 0,0,θ 1]=1):
    dotProduct ell ((planeMatrix θ η z).col 0)=z 1:=by
  have he:dotProduct ell ((planeMatrix θ η z).col 0)=
      z 1*dotProduct ell ![θ 0,0,θ 1]:=by
    simp [dotProduct,Fin.sum_univ_succ,planeMatrix,Matrix.col,h0] <;>ring
  rw [he,h1,mul_one]

theorem plane_row_probe (θ η:Fin 2→K) (z:Fin 4→K) (q:Vec3 K)
    (h0:q 0+q 1=0) (h1:dotProduct (![0,-η 0,η 1]:Vec3 K) q=1):
    dotProduct ((planeMatrix θ η z).row 1) q=z 2:=by
  have he:dotProduct ((planeMatrix θ η z).row 1) q=
      z 0*(q 0+q 1)+z 2*dotProduct (![0,-η 0,η 1]:Vec3 K) q:=by
    simp [dotProduct,Fin.sum_univ_succ,planeMatrix,Matrix.row] <;>ring
  rw [he,h0,h1,mul_zero,mul_one,zero_add]

namespace ExactTriangleChart
variable {K:Type*} [Field K] (D:ExactTriangleChart K)

def residualCoeffV (B:D.normalV.normalSpace) (i:Fin 10):K:=D.R.beta B.val i

theorem normalized_V_raw_solos (B:D.normalV.normalSpace):
    M3Foundation.TwoTriangle.beta B.val D.C.V7=0 ∧
      M3Foundation.TwoTriangle.beta B.val D.C.V8=0:=by
  have h0:D.normalV.s₀ B.val=0:=LinearMap.mem_ker.mp B.property.1
  have h1:D.normalV.s₁ B.val=0:=LinearMap.mem_ker.mp B.property.2
  change (D.C.extend D.R).beta B.val (Sum.inl 7)=0 at h0
  change (D.C.extend D.R).beta B.val (Sum.inl 8)=0 at h1
  exact ⟨(raw_beta_eq (D.C.extend D.R) B.val (Sum.inl 7)).trans h0,
    (raw_beta_eq (D.C.extend D.R) B.val (Sum.inl 8)).trans h1⟩

theorem normalized_corner_X (B:D.normalV.normalSpace):
    (∑ i:Fin 10,D.residualCoeffV B i • dyad ((D.R.U i).col 0) ((D.R.W i).row 1))=
      B.val 1 0 • cornerD:=by
  ext i j
  have hs:=D.normalized_V_raw_solos B
  have he:=M3Foundation.TwoTriangle.residual_corner_X D.C D.R D.exact B.val hs.1 hs.2 i j
  simp_rw [raw_beta_eq] at he
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,dyad,Matrix.vecMulVec_apply,Matrix.transpose_apply,Matrix.col,Matrix.row,residualCoeffV]
  rw [cornerD_eq]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using he

theorem normalized_corner_Y (B:D.normalV.normalSpace) (ell:Vec3 K) (he:ell 1=0):
    (∑ i:Fin 10,(D.residualCoeffV B i*dotProduct ell ((D.R.W i).col 2)) • (D.R.U i).col 0)=
      dotProduct ell (B.val.col 0) • (![0,0,1]:Vec3 K):=by
  funext j
  have hs:=D.normalized_V_raw_solos B
  have h:=M3Foundation.TwoTriangle.residual_corner_Y D.C D.R D.exact B.val hs.1 hs.2 ell he j
  simp_rw [raw_beta_eq,M3Foundation.TwoTriangle.ev_colWeight] at h
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,residualCoeffV,Matrix.col,dotProduct]
  fin_cases j <;>simpa [mul_assoc,mul_comm,mul_left_comm] using h

theorem normalized_corner_K (B:D.normalV.normalSpace) (q:Vec3 K) (hq:q 0+q 1=0):
    (∑ i:Fin 10,(D.residualCoeffV B i*dotProduct ((D.R.U i).row 2) q) • (D.R.W i).row 1)=
      dotProduct (B.val.row 1) q • (![0,0,1]:Vec3 K):=by
  funext j
  have hs:=D.normalized_V_raw_solos B
  have h:=M3Foundation.TwoTriangle.residual_corner_K D.C D.R D.exact B.val hs.1 hs.2 q hq j
  simp_rw [raw_beta_eq,M3Foundation.TwoTriangle.ev_rowWeight] at h
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,residualCoeffV,Matrix.row,dotProduct]
  fin_cases j <;>simpa [mul_assoc,mul_comm,mul_left_comm] using h

theorem normalized_doubleTop (B:D.normalV.normalSpace):
    (∑ i:Fin 10,D.residualCoeffV B i • Matrix.vecMulVec
      (maskEval (M3Foundation.TwoTriangle.forward (D.C.x 5)) (D.R.U i))
      (maskEval (M3Foundation.TwoTriangle.reverse (D.C.x 1)) (D.R.W i)))=
      M3Foundation.TwoTriangle.doubleTop (D.C.x 1) (D.C.x 5) B.val:=by
  ext i j
  have h:=M3Foundation.TwoTriangle.residual_doubleTop D.C D.R D.exact B.val i j
  simp_rw [raw_beta_eq] at h
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,residualCoeffV]
  change (∑ x:Fin 10,D.R.beta B.val x*(M3Foundation.TwoTriangle.ev (M3Foundation.TwoTriangle.forward (D.C.x 5) i) (D.R.U x)*M3Foundation.TwoTriangle.ev (M3Foundation.TwoTriangle.reverse (D.C.x 1) j) (D.R.W x)))=_
  simpa only [mul_assoc,mul_comm,mul_left_comm] using h

end ExactTriangleChart
#print axioms raw_beta_eq
#print axioms ExactTriangleChart.normalized_corner_X
#print axioms ExactTriangleChart.normalized_corner_Y
#print axioms ExactTriangleChart.normalized_corner_K
#print axioms ExactTriangleChart.normalized_doubleTop
end M3TwoTriangle
