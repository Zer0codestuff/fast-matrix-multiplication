import SymbolicHankelRank
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms MvPolynomial
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem rationalRowGauge_eval (A:(Fin 3→SourceField K)≃ₗ[SourceField K](Fin 3→SourceField K))
    (x:Fin 3→SourceField K): (rationalRowGauge A).mulVec x=A.symm x:=by
  funext p
  exact RationalConic.gaugeDualRows_apply A x p

set_option pp.fullNames true
#print axioms rationalRowGauge_eval
end M3Integration
