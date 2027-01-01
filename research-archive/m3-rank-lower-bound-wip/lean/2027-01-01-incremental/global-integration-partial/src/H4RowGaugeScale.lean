import H4RationalRowGaugeEval
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms MvPolynomial
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem rationalRowGauge_eval_scaled (A:(Fin 3→SourceField K)≃ₗ[SourceField K](Fin 3→SourceField K))
    (x a:Fin 3→SourceField K) (s:SourceField K) (h:x=s • A a):
    (rationalRowGauge A).mulVec x=s • a := by
  rw [rationalRowGauge_eval,h,map_smul,A.symm_apply_apply]

set_option pp.fullNames true
#print axioms rationalRowGauge_eval_scaled
end M3Integration
