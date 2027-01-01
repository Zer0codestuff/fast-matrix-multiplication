import H4RowGaugeScale
import SymbolicZeroStationMovingData
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms MvPolynomial
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem h4_symbolic_eval_gate {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    (i:I) (hi:S.S.w i≠0):
    (rationalRowGauge S.S.A).mulVec (((symbolicTape T).U i).mulVec (symbolicSource K))=
      S.sigma i • affineQuad (S.S.t (S.S.g i)):=by
  rw [rationalRowGauge_eval (K:=K)]
  rw [S.hEval i hi, map_smul, S.S.A.symm_apply_apply]

set_option pp.fullNames true
#print axioms h4_symbolic_eval_gate
end M3Integration
