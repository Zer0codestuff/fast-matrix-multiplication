import H5GroupedScalarLine
import H5EvaluationNativeColumns
import H5PrimitiveResponse

/-! Scalar grouped numerator, including an optional exceptional
individual group. Its primitive factor reflects every weighted
group bank, with a genuine degree budget from seven native
moments. -/
noncomputable section
namespace M3Integration
open Classical Module Polynomial M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def h5ScalarAdjugateNumerator {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {S:RationalZeroStationData T} {D:H5RawFrame S.r}
    (R:H5RationalResponseFrame T S D) (g:h5Response R):Matrix (Fin 2) (Fin 3) (SourceField K)[X]:=
  (h5FrameResponseMatrix R g).map Polynomial.C*(h5EvaluationPolynomial D).adjugate

theorem h5_scalar_matrix_numerator
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    {D:H5RawFrame S.S.r} (R:H5RationalResponseFrame T S.S D)
    (g:h5Response R) (c:Fin S.S.n→SourceField K)
    (hc:∀j,h5GroupedResponse R j=c j • g):
    (h5EvaluationPolynomial D).det •
      (fun p q=>momentNumerator S.S.t (fun j=>h5ProjectedGroupBank S R.probe j p q) 0:
        Matrix (Fin 2) (Fin 3) (SourceField K)[X])=
      momentNumerator S.S.t c 0 • h5ScalarAdjugateNumerator R g := by
  let F:=SourceField K
  let B:=h5ProjectedGroupBank S R.probe
  let Z:=h5EvaluationPolynomial D
  let A:Matrix (Fin 2) (Fin 3) F[X]:=fun p q=>momentNumerator S.S.t (fun j=>B j p q) 0
  have hm(p q)(k:Nat)(hk:k<2):∑j:Fin S.S.n,B j p q*(S.S.t j)^k=0:=by
    have hh:=congrFun (congrFun (h5_projected_group_seven_moments h S R.probe R.hAnn ⟨k,by omega⟩) p) q
    simpa [B,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_comm] using hh
  have he(j:Fin S.S.n):B j*(∑k:Fin 3,(S.S.t j)^k.val • h5EvaluationCoeff D k)=
      c j • h5FrameResponseMatrix R g:=by
    rw [h5_eval_coeff_sum,h5_frameResponse_grouped S R,hc,h5_frameResponse_smul]
  have hNZ:=scalar_response_numerator S.S.t B (h5EvaluationCoeff D) c (h5FrameResponseMatrix R g) hm he
  change A*Z=momentNumerator S.S.t c 0 • (h5FrameResponseMatrix R g).map Polynomial.C at hNZ
  have hh:=congrArg (fun M:Matrix (Fin 2) (Fin 3) F[X]=>M*Z.adjugate) hNZ
  rw [Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at hh
  exact hh

theorem h5_scalar_primitive_budget
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    {D:H5RawFrame S.S.r} (R:H5RationalResponseFrame T S.S D)
    (g:h5Response R) (c:Fin S.S.n→SourceField K)
    (hc:∀j,h5GroupedResponse R j=c j • g)
    (hDet:(h5EvaluationPolynomial D).det≠0):
    ∃ (gcd scalar:(SourceField K)[X]) (N:Fin 2×Fin 3→(SourceField K)[X]),
      gcd≠0∧scalar≠0∧N≠0∧PrimitiveVector N∧
      (∀j,h5ScalarAdjugateNumerator R g j.1 j.2=gcd*N j)∧
      (∀j,N j≠0→(N j).natDegree+7≤S.S.n-1)∧
      (∀i,∃a:SourceField K,∀j,h5ProjectedGroupBank S R.probe i j.1 j.2=a*(N j).eval (S.S.t i)) := by
  let F:=SourceField K
  let W:Fin S.S.n→Fin 2×Fin 3→F:=fun j p=>h5ProjectedGroupBank S R.probe j p.1 p.2
  obtain ⟨j,hj⟩:=h5_projected_group_nonzero h S R.probe R.hProbe
  have hW:∃i p,W i p≠0:=by
    by_contra hn
    push Not at hn
    apply hj
    ext p q
    exact hn j (p,q)
  have hm(p:Fin 2×Fin 3)(k:Nat)(hk:k<7):∑ j,W j p*(S.S.t j)^k=0:=by
    have hh:=congrFun (congrFun (h5_projected_group_seven_moments h S R.probe R.hAnn ⟨k,hk⟩) p.1) p.2
    simpa [W,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_comm] using hh
  have he(p:Fin 2×Fin 3):(h5EvaluationPolynomial D).det*bankNumerator S.S.t W p=
      momentNumerator S.S.t c 0*h5ScalarAdjugateNumerator R g p.1 p.2:=by
    exact congrFun (congrFun (h5_scalar_matrix_numerator h S R g c hc) p.1) p.2
  obtain ⟨gcd,scalar,N,hg,hs,hN,hPrim,hfac,hResp,hdeg,hNode⟩:=
    primitive_response_degree_budget S.S.t W S.S.ht hW 7 hm
      (fun p=>h5ScalarAdjugateNumerator R g p.1 p.2) (h5EvaluationPolynomial D).det
      (momentNumerator S.S.t c 0) hDet he
  exact ⟨gcd,scalar,N,hg,hs,hN,hPrim,hfac,fun j hj=>by simpa using hdeg j hj,hNode⟩

set_option pp.fullNames true
#print axioms h5_scalar_matrix_numerator
#print axioms h5_scalar_primitive_budget
end M3Integration
