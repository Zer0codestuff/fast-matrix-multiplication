import H4ResponderPairDefs
import H4SymbolicEvalGate
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms MvPolynomial
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem symbolic_h4_active_pair {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    (D:H4MatchedGauge T S.S) (probe:Fin 2→Fin 3→SourceField K) (i:I) (hi:S.S.w i≠0):
    symbolicH4Pair S.S D probe i=affineBlockPair (S.S.t (S.S.g i)) (symbolicH4Pair S.S D probe i).1 := by
  have hA:=h4_symbolic_eval_gate S i hi
  exact chainResponsePair_affine (symbolicTape T) (symbolicSource K) probe S.S.r
    (rationalRowGauge S.S.A) D.c0 D.c1 D.c2 i (S.sigma i) (S.S.t (S.S.g i)) hA

set_option pp.fullNames true
#print axioms symbolic_h4_active_pair
end M3Integration
