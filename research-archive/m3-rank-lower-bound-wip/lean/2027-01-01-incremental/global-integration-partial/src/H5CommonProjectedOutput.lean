import H5LiteralCommonColumn
import H5OrdinaryNormalEvaluation
import H5ShiftedResponse
import SymbolicZeroStationMovingData

/-! A common projected output line on ordinary full-evaluation
nodes reflects to a literal common columnbank. Projection of
fixed literal columns is projectively injective at the rational
generic source. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem h5_ordinary_response_line_to_columns
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    (D:H5RawFrame S.S.r) (N:H5LeftNullData S.S.r)
    (hRank:(movingHankel6 S.S.r).rank=5)
    (hLong:Module.finrank (SourceField K) (longNormalBank S.S.r)=4)
    (probe:Fin 2→Fin 3→SourceField K)
    (i:I) (hi:S.S.w i≠0) (hj:(quinticPoly N.b).eval (S.S.t (S.S.g i))≠0)
    (v:Fin 2→SourceField K)
    (hLine:∀ X∈(longNormalBank S.S.r).map (longPhysicalLin (rationalRowGauge S.S.A)),
      probeLin probe (((symbolicTape T).V i*X*(symbolicTape T).U i).mulVec (symbolicSource K))∈SourceField K∙v):
    ∀ q:Fin 3,probeLin probe (sourceConstVec ((T.V i).col q))∈SourceField K∙v := by
  let F:=SourceField K
  let a:=S.S.A (affineQuad (S.S.t (S.S.g i)))
  have hG:(rationalRowGauge S.S.A).mulVec a=affineQuad (S.S.t (S.S.g i)):=by
    rw [rationalRowGauge_mulVec_symm];exact S.S.A.symm_apply_apply _
  have hsurj:=h5_ordinary_normal_eval_surjective S.S.r D N hRank hLong _ a _ hG hj
  exact h5_ordinary_output_line_core ((symbolicTape T).U i) ((symbolicTape T).V i)
    (symbolicSource K) a (S.sigma i) (S.hsigma i hi) (S.hEval i hi) _ hsurj probe v hLine

set_option pp.fullNames true
#print axioms h5_ordinary_response_line_to_columns
end M3Integration
