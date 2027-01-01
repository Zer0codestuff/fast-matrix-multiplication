import ConicFiveUniqueness
import TangentGaugeNoQuad

/-! A smooth split conic contains no two-dimensional linear space.
The polarization identity is a square, so the exact guard includes
characteristic two, without derivatives or dividing by two. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
variable {K:Type*} [Field K]

theorem conic_two_sum_same_ray (x y:Fin 3→K)
    (hx:x≠0) (hqx:conicEquation x=0) (hqy:conicEquation y=0)
    (hqs:conicEquation (x+y)=0) : y∈K∙x := by
  have hpol:x 0*y 2+y 0*x 2-2*x 1*y 1=0:=by
    simp only [conicEquation,Pi.add_apply] at hqx hqy hqs
    linear_combination hqs-hqx-hqy
  have hqx':x 0*x 2=x 1*x 1:=sub_eq_zero.mp hqx
  have hqy':y 0*y 2=y 1*y 1:=sub_eq_zero.mp hqy
  by_cases hx0:x 0=0
  · have hx1:x 1=0:=by rw [hx0,zero_mul] at hqx';exact (mul_eq_zero.mp hqx'.symm).elim id id
    have hx2:x 2≠0:=by
      intro hz
      exact hx (by funext p;fin_cases p <;> assumption)
    have hy0:y 0=0:=by
      simp [hx0,hx1] at hpol
      exact hpol.resolve_right hx2
    have hy1:y 1=0:=by rw [hy0,zero_mul] at hqy';exact (mul_eq_zero.mp hqy'.symm).elim id id
    refine Submodule.mem_span_singleton.mpr ⟨y 2/x 2,?_⟩
    funext p
    fin_cases p <;> simp [hx0,hx1,hy0,hy1,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hx2]
  · have hh:(x 0*y 1-y 0*x 1)^2=0:=by
      calc
        _=x 0*y 0*(x 0*y 2+y 0*x 2-2*x 1*y 1)+
          (x 0)^2*(y 1*y 1-y 0*y 2)+(y 0)^2*(x 1*x 1-x 0*x 2):=by ring
        _=0:=by rw [hpol,hqx',hqy',sub_self,sub_self];ring
    have hc:x 0*y 1=y 0*x 1:=sub_eq_zero.mp ((pow_eq_zero_iff (by decide:2≠0)).mp hh)
    have hc2:x 0*y 2=y 0*x 2:=by
      apply mul_left_cancel₀ hx0
      -- The conic polarization and first-coordinate proportionality
      -- also give x0²*y2=y0*x0*x2 without dividing by y0.
      have hp:=congrArg (fun z:K=>x 0*z) hpol
      linear_combination hp + 2*x 1*hc + 2*y 0*(hqx'.symm)
    refine Submodule.mem_span_singleton.mpr ⟨y 0/x 0,?_⟩
    funext p
    fin_cases p
    · simp [Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hx0]
    · change (y 0/x 0)*x 1=y 1
      field_simp [hx0]
      linear_combination -hc
    · change (y 0/x 0)*x 2=y 2
      field_simp [hx0]
      linear_combination -hc2

set_option pp.fullNames true
#print axioms conic_two_sum_same_ray
end M3Integration
