import H5EvaluationCoefficients
import H5GroupedPhysicalResponse

/-! The three columns of the polynomial evaluation chart are
evaluations of the actual first short shift and the two physical
complement normals. This identifies polynomial interpolation
with the native response bank, not an abstract substitute. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def h5ComplementElement {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {S:RationalZeroStationData T} (D:H5RawFrame S.r) (j:Fin 2):h5NormalSpace S:=
  ⟨longPhysicalLin (rationalRowGauge S.A) (D.Q j),⟨D.Q j,D.hQ j,rfl⟩⟩

def h5EvalElements {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {S:RationalZeroStationData T} (D:H5RawFrame S.r):Fin 3→h5NormalSpace S:=
  ![h5ShiftElement D 0,h5ComplementElement D 0,h5ComplementElement D 1]

theorem h5_complement_eval {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {S:RationalZeroStationData T} (D:H5RawFrame S.r) (j:Fin 2) (t:SourceField K):
    (h5ComplementElement D j).val.mulVec (S.A (affineQuad t))=evalLong t (D.Q j) := by
  change ((Matrix.of fun s p=>D.Q j (p,s))*rationalRowGauge S.A).mulVec (S.A (affineQuad t))=_
  rw [←Matrix.mulVec_mulVec,rationalRowGauge_mulVec_symm,S.A.symm_apply_apply]
  funext q
  simp [Matrix.mulVec,dotProduct,affineQuad,evalLong,Fin.sum_univ_three]
  ring

theorem h5_eval_column_physical {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {S:RationalZeroStationData T} (D:H5RawFrame S.r) (t:SourceField K) (j:Fin 3):
    (h5EvalElements D j).val.mulVec (S.A (affineQuad t))=(h5EvaluationMatrix D t).col j := by
  fin_cases j
  · exact h5_shift_zero_eval_lead D t
  · exact h5_complement_eval D 0 t
  · exact h5_complement_eval D 1 t

def h5FrameResponseMatrix {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {S:RationalZeroStationData T} {D:H5RawFrame S.r}
    (R:H5RationalResponseFrame T S D) (x:h5Response R):Matrix (Fin 2) (Fin 3) (SourceField K):=
  fun p q=>h5ResponseEval R (h5EvalElements D q) x p

theorem h5_frameResponse_grouped {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    {D:H5RawFrame S.S.r} (R:H5RationalResponseFrame T S.S D) (j:Fin S.S.n):
    h5ProjectedGroupBank S R.probe j*h5EvaluationMatrix D (S.S.t j)=
    h5FrameResponseMatrix R (h5GroupedResponse R j) := by
  ext p q
  have he:=congrFun (h5_grouped_response_eval S R j (h5EvalElements D q)) p
  rw [h5_eval_column_physical] at he
  change (h5ProjectedGroupBank S R.probe j).mulVec ((h5EvaluationMatrix D (S.S.t j)).col q) p=_
  exact he.symm

theorem h5_frameResponse_label {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    {D:H5RawFrame S.S.r} (R:H5RationalResponseFrame T S.S D) (i:I) (hi:S.S.w i≠0):
    (S.sigma i) • (projectedVBank R.probe ((symbolicTape T).V i)*h5EvaluationMatrix D (S.S.t (S.S.g i)))=
    h5FrameResponseMatrix R (h5LabelResponse R i) := by
  ext p q
  have he:=congrFun (h5_label_eval_formula R i (h5EvalElements D q)) p
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,S.hEval i hi,Matrix.mulVec_smul,
    h5_eval_column_physical,Matrix.mulVec_smul,map_smul] at he
  change (S.sigma i)*((projectedVBank R.probe ((symbolicTape T).V i)*
    h5EvaluationMatrix D (S.S.t (S.S.g i))) p q)=_
  rw [show h5FrameResponseMatrix R (h5LabelResponse R i) p q=h5ResponseEval R (h5EvalElements D q) (h5LabelResponse R i) p from rfl,he]
  change _=S.sigma i*probeLin R.probe (((symbolicTape T).V i).mulVec
    ((h5EvaluationMatrix D (S.S.t (S.S.g i))).col q)) p
  congr 1
  change (((Matrix.of R.probe)*(symbolicTape T).V i).mulVec
    ((h5EvaluationMatrix D (S.S.t (S.S.g i))).col q)) p=_
  rw [←Matrix.mulVec_mulVec]
  rfl

theorem h5_frameResponse_smul {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {S:RationalZeroStationData T} {D:H5RawFrame S.r}
    (R:H5RationalResponseFrame T S D) (x:h5Response R) (c:SourceField K):
    h5FrameResponseMatrix R (c • x)=c • h5FrameResponseMatrix R x := by
  ext p q
  change h5ResponseEval R _ (c • x) p=c*h5ResponseEval R _ x p
  rw [map_smul]
  rfl

theorem h5_frameResponse_add {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {S:RationalZeroStationData T} {D:H5RawFrame S.r}
    (R:H5RationalResponseFrame T S D) (x y:h5Response R):
    h5FrameResponseMatrix R (x+y)=h5FrameResponseMatrix R x+h5FrameResponseMatrix R y := by
  ext p q
  change h5ResponseEval R _ (x+y) p=h5ResponseEval R _ x p+h5ResponseEval R _ y p
  rw [map_add]
  rfl

set_option pp.fullNames true
#print axioms h5_complement_eval
#print axioms h5_eval_column_physical
#print axioms h5_frameResponse_grouped
#print axioms h5_frameResponse_label
#print axioms h5_frameResponse_smul
#print axioms h5_frameResponse_add
end M3Integration
