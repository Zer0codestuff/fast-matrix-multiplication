import H5NativeGroupMoments

/-! Exact group response identity: the weighted sum of literal
native response columns equals the projected group bank composed
with evaluation at that group’s conic point. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def h5GroupedResponse {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {S:RationalZeroStationData T} {D:H5RawFrame S.r}
    (R:H5RationalResponseFrame T S D) (j:Fin S.n):h5Response R:=
  ∑i∈Finset.univ.filter (fun i=>S.g i=j),S.w i • h5LabelResponse R i

theorem h5_grouped_response_eval {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    {D:H5RawFrame S.S.r} (R:H5RationalResponseFrame T S.S D)
    (j:Fin S.S.n) (X:h5NormalSpace S.S):
    h5ResponseEval R X (h5GroupedResponse R j)=
      (h5ProjectedGroupBank S R.probe j).mulVec (X.val.mulVec (S.S.A (affineQuad (S.S.t j)))):=by
  rw [h5GroupedResponse,map_sum,h5ProjectedGroupBank,Matrix.sum_mulVec]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul,h5_label_eval_formula]
  by_cases hw:S.S.w i=0
  · simp [hw]
  · have hg:S.S.g i=j:=(Finset.mem_filter.mp hi).2
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,S.hEval i hw,hg,
      Matrix.mulVec_smul,Matrix.mulVec_smul,map_smul,Matrix.smul_mulVec]
    change S.S.w i • S.sigma i • (Matrix.of R.probe).mulVec (((symbolicTape T).V i).mulVec (X.val.mulVec (S.S.A (affineQuad (S.S.t j)))))=
      (S.S.w i*S.sigma i) • ((Matrix.of R.probe)*(symbolicTape T).V i).mulVec (X.val.mulVec (S.S.A (affineQuad (S.S.t j))))
    rw [smul_smul,Matrix.mulVec_mulVec]

theorem h5_shift_zero_eval_lead {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {S:RationalZeroStationData T} (D:H5RawFrame S.r) (t:SourceField K):
    (h5ShiftedNormal D 0).mulVec (S.A (affineQuad t))=h5LeadVector D t := by
  rw [h5ShiftedNormal,shifted_short_eval_general,rationalRowGauge_mulVec_symm,S.A.symm_apply_apply]
  simp [affineQuad,h5LeadVector,shortRow]

theorem h5_grouped_short_eval {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    {D:H5RawFrame S.S.r} (R:H5RationalResponseFrame T S.S D) (j:Fin S.S.n):
    h5ShortResponseEval R 0 (h5GroupedResponse R j)=
      (h5ProjectedGroupBank S R.probe j).mulVec (h5LeadVector D (S.S.t j)):=by
  change h5ResponseEval R (h5ShiftElement D 0) _=_
  rw [h5_grouped_response_eval]
  exact congrArg _ (h5_shift_zero_eval_lead D _)

theorem h5_grouped_short_relation {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    {D:H5RawFrame S.S.r} (R:H5RationalResponseFrame T S.S D) (j:Fin S.S.n):
    h5ShortResponseEval R 1 (h5GroupedResponse R j)=
      S.S.t j • h5ShortResponseEval R 0 (h5GroupedResponse R j) := by
  rw [h5GroupedResponse,map_sum,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [map_smul]
  by_cases hw:S.S.w i=0
  · simp [hw]
  · rw [h5_short_response_relation S R i hw,(Finset.mem_filter.mp hi).2,smul_comm (S.S.w i)]

theorem h5_grouped_lead_sum_zero {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h:T.BrentExact) {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    {D:H5RawFrame S.S.r} (R:H5RationalResponseFrame T S.S D):
    ∑j:Fin S.S.n,h5ShortResponseEval R 0 (h5GroupedResponse R j)=0 := by
  simp_rw [h5_grouped_short_eval,h5LeadVector,Matrix.mulVec_add,Matrix.mulVec_smul]
  rw [Finset.sum_add_distrib,←Matrix.sum_mulVec]
  have he:(∑j:Fin S.S.n,S.S.t j • (h5ProjectedGroupBank S R.probe j).mulVec (shortRow S.S.r 1 D.x))=
      (∑j:Fin S.S.n,S.S.t j • h5ProjectedGroupBank S R.probe j).mulVec (shortRow S.S.r 1 D.x):=by
    simp [Matrix.sum_mulVec,Matrix.smul_mulVec]
  rw [he]
  have h0:=h5_projected_group_seven_moments h S R.probe R.hAnn 0
  have h1:=h5_projected_group_seven_moments h S R.probe R.hAnn 1
  simp at h0 h1
  rw [h0,h1,Matrix.zero_mulVec,Matrix.zero_mulVec,add_zero]

set_option pp.fullNames true
#print axioms h5_grouped_response_eval
#print axioms h5_shift_zero_eval_lead
#print axioms h5_grouped_short_eval
#print axioms h5_grouped_short_relation
#print axioms h5_grouped_lead_sum_zero
end M3Integration
