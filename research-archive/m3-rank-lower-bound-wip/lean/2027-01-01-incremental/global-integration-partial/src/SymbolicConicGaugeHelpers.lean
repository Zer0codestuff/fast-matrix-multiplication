import SymbolicLiteralLowRay
import ZeroStationSevenGroupExclusion
import SymbolicInactiveBank

/-! At least one high literal must be present in the rational
zero-station chart; five distinct active low directions would force
every literal active U to be low. Hence at most four low directions,
and the exact seven-moment obstruction requires at least eight nodes. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3NoConic MvPolynomial
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem eq_div_smul_of_smul_eq {F V:Type*} [Field F] [AddCommGroup V] [Module F V]
    (r s:F) (hr:r≠0) (a b:V) (h:r • a=s • b):a=(s/r) • b := by
  calc
    a = r⁻¹ • (r • a) := by rw [smul_smul,inv_mul_cancel₀ hr,one_smul]
    _ = _ := by rw [h,smul_smul,div_eq_mul_inv,mul_comm]

theorem affine_quad_conic_zero_field {F:Type*} [Field F] (t:F):
    conicEquation (affineQuad t)=0 := by
  simp [conicEquation,affineQuad,pow_two]

theorem quad_affine_gauge_zero_field {F:Type*} [Field F]
    (A:(Fin 3→F)≃ₗ[F](Fin 3→F)) (c:Fin 6→F) (mu s t:F)
    (hpull:∀ x,quad c (A x)=mu*conicEquation x):
    quad c (s • A (affineQuad t))=0 := by
  rw [quad_smul,hpull,affine_quad_conic_zero_field,mul_zero,mul_zero]

set_option pp.fullNames true
#print axioms eq_div_smul_of_smul_eq
#print axioms affine_quad_conic_zero_field
#print axioms quad_affine_gauge_zero_field
end M3Integration
