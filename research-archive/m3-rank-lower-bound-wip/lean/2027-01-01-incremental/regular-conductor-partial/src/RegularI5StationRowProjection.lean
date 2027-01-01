import RegularI5FixedLowResidual
import RegularLawRankZeroTerminal
/-! Station quotient rows and the exact binary deviation normal. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]
theorem binary_station_annihilator_nonzero_on_deviation
    (a k p b q:Fin 3→K)(ha:a≠0)(hk:k≠0)(hp:p∉K∙k)
    (hka:dotProduct k a=0)(hpa:dotProduct p a=0)
    (hb:b≠0)(hkb:dotProduct k b=0)(hqb:dotProduct q b=0)(hqa:dotProduct q a≠0):
    dotProduct p b≠0:=by
  intro hz
  have hh:=two_annihilator_ray_given k p a hk hp ha hka hpa b hkb hz
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hh
  have ht0:t≠0:=fun he=>hb (by rw [←ht,he,zero_smul])
  rw [←ht,dotProduct_smul,smul_eq_mul] at hqb
  exact mul_ne_zero ht0 hqa hqb

theorem station_extra_row_eta_nonzero
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (eta a k p:Fin 3→K)(ha:a≠0)(hk:k≠0)(hp:p∉K∙k)
    (hka:dotProduct k a=0)(hpa:dotProduct p a=0)
    (e:I)(hU:Matrix.vecMul k (T.U e)=0)(hEval:(T.U e).mulVec eta∉K∙a):
    dotProduct (Matrix.vecMul p (T.U e)) eta≠0:=by
  intro hz
  apply hEval
  apply two_annihilator_ray_given k p a hk hp ha hka hpa
  · rw [Matrix.dotProduct_mulVec,hU,zero_dotProduct]
  · rwa [Matrix.dotProduct_mulVec]

#print axioms binary_station_annihilator_nonzero_on_deviation
#print axioms station_extra_row_eta_nonzero
end M3Atoms
