import H5RootTestRelease
import H5EvaluationNativeColumns
import NativeSubspaceNormalGuard
import HinvMappedProbes
import AffineQuadMDS

/-! The finite exceptional-root test belongs to the actual physical
E5, with a nonzero row annihilating the evaluated normal plane.
Three distinct roots with the same physical row would give a full
rowbank, contradicting the native rank-one normal guard. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {F:Type*} [Field F]

theorem trace_pair_outer_apply (a s:Fin 3→F) (X:MatThree F):
    tracePairLin (Matrix.vecMulVec a s) X=dotProduct s (X.mulVec a) := by
  change (∑i:Fin 3,∑j:Fin 3,a i*s j*X j i)=∑j:Fin 3,s j*(∑i:Fin 3,X j i*a i)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def h5FiniteRootRow {r:Fin 7→Fin 3→SourceField K} (N:H5LeftNullData r) (z:SourceField K):Fin 3→SourceField K:=
  (quarticHankelTest r (quinticRootCoeffs z N.b)).row 0

theorem h5_finite_root_bank_mem
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (S:RationalZeroStationData T)
    (N:H5LeftNullData S.r) (z:SourceField K) (hz:(quinticPoly N.b).eval z=0):
    let E:=Submodule.span (SourceField K) (Set.range S.C)
    Matrix.vecMulVec (S.A (affineQuad z)) (h5FiniteRootRow N z)∈E∧h5FiniteRootRow N z≠0 := by
  intro E
  let F:=SourceField K
  let q:=quinticRootCoeffs z N.b
  let C:=∑j:Fin 5,q j • S.C j
  have hz':∑j:Fin 6,N.b j*z^j.val=0:=by rw [←quinticPoly_eval];exact hz
  have hC:C∈E:=Submodule.sum_mem _ (fun j _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩))
  have hC0:C≠0:=by
    intro he
    exact quinticRootCoeffs_nonzero z N.b N.hb hz' (funext fun j=>Fintype.linearIndependent_iff.mp S.hCI q he j)
  have hG:rationalRowGauge S.A*C=quarticHankelTest S.r q:=by
    simp [C,quarticHankelTest,Matrix.mul_sum,Matrix.mul_smul,rationalRowGauge_test T S]
  have hRow:rationalRowGauge S.A*C=Matrix.vecMulVec (affineQuad z) (h5FiniteRootRow N z):=by
    rw [hG]
    exact hankel_left_null_root_rankone S.r N.b z N.h0 N.h1 hz'
  have hOuter:C=Matrix.vecMulVec (S.A (affineQuad z)) (h5FiniteRootRow N z):=
    root_test_ungauge _ (rationalRowGauge_det_ne_zero S.A) S.A
      (fun x=>by rw [rationalRowGauge_mulVec_symm,S.A.symm_apply_apply]) C _ _ hRow
  exact ⟨hOuter ▸ hC,fun he=>hC0 (by rw [hOuter,he,Matrix.vecMulVec_zero])⟩

theorem h5_finite_root_row_ann
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (S:RationalZeroStationData T)
    (D:H5RawFrame S.r) (N:H5LeftNullData S.r) (z:SourceField K)
    (hz:(quinticPoly N.b).eval z=0):
    (h5EvaluationMatrix D z).transpose.mulVec (h5FiniteRootRow N z)=0 := by
  have hC:Matrix.vecMulVec (S.A (affineQuad z)) (h5FiniteRootRow N z)∈
      Submodule.span (SourceField K) (Set.range S.C):=(h5_finite_root_bank_mem S N z hz).1
  funext j
  let X:=h5EvalElements D j
  obtain ⟨x,hx,hX⟩:=X.property
  have hAnn:=longPhysical_normal_mem (rationalRowGauge S.A) S.r S.C (rationalRowGauge_test T S)
    x hx _ hC
  rw [hX,trace_pair_outer_apply] at hAnn
  change dotProduct (h5FiniteRootRow N z) ((h5EvalElements D j).val.mulVec (S.A (affineQuad z)))=0 at hAnn
  rw [h5_eval_column_physical] at hAnn
  change (∑q:Fin 3,(h5EvaluationMatrix D z) q j*h5FiniteRootRow N z q)=0
  simpa [Matrix.col,dotProduct,mul_comm] using hAnn

set_option pp.fullNames true
#print axioms trace_pair_outer_apply
#print axioms h5_finite_root_bank_mem
#print axioms h5_finite_root_row_ann
end M3Integration
