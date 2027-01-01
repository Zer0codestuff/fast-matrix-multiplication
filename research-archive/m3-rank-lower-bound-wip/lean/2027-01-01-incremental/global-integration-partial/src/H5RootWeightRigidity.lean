import WeightedDyadSylvester
import H5LeftNull

/-! A one-dimensional full-support relation on the first subtotal
bank prevents two distinct simple-root weights from having the
same rank-one ordinary output direction. This is purely linear
algebra on actual aggregate labels; no moving-gauge identification. -/
noncomputable section
namespace M3Integration
open Classical Module Polynomial M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {F J X:Type*} [Field F] [Fintype J] [AddCommGroup X] [Module F X]

theorem kernel_line_forces_weight_proportional
    (U:J→X) (w1 w2 b h:J→F)
    (hK:(bankMap U).ker=F∙h) (hFull:∀i,h i≠0)
    (hw1:∀i,w1 i≠0) (hw2:∀i,w2 i≠0) (hb:∃i,b i≠0)
    (h1:bankMap U (fun i=>w1 i*b i)=0) (h2:bankMap U (fun i=>w2 i*b i)=0):
    ∃c:F,c≠0∧∀i,w1 i=c*w2 i := by
  have hm1:(fun i=>w1 i*b i)∈F∙h:=hK ▸ LinearMap.mem_ker.mpr h1
  have hm2:(fun i=>w2 i*b i)∈F∙h:=hK ▸ LinearMap.mem_ker.mpr h2
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm1
  obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp hm2
  have hC(i:J):c*h i=w1 i*b i:=congrFun hc i
  have hD(i:J):d*h i=w2 i*b i:=congrFun hd i
  obtain ⟨j,hj⟩:=hb
  have hc0:c≠0:=by intro hz;exact mul_ne_zero (hw1 j) hj (by rw [←hC j,hz,zero_mul])
  have hd0:d≠0:=by intro hz;exact mul_ne_zero (hw2 j) hj (by rw [←hD j,hz,zero_mul])
  have hb0(i:J):b i≠0:=by intro hz;exact mul_ne_zero hc0 (hFull i) (by rw [hC i,hz,mul_zero])
  refine ⟨c/d,div_ne_zero hc0 hd0,?_⟩
  intro i
  apply mul_right_cancel₀ (hb0 i)
  rw [←hC i,mul_assoc,←hD i]
  field_simp [hd0] <;> ring

variable [DecidableEq J]

theorem distinct_root_weights_not_prop (x:J→F) (p:F[X]) (z1 z2:F)
    (hz:z1≠z2) (hx:Function.Injective x) (hJ:2≤Fintype.card J)
    (hp:∀j,p.eval (x j)≠0) (h1:∀j,x j≠z1) (h2:∀j,x j≠z2):
    ¬∃c:F,∀j,p.eval (x j)/(x j-z1)=c*(p.eval (x j)/(x j-z2)) := by
  rintro ⟨c,hc⟩
  have he(j:J):x j-z2=c*(x j-z1):=by
    have hh:=hc j
    have hu1:=sub_ne_zero.mpr (h1 j)
    have hu2:=sub_ne_zero.mpr (h2 j)
    field_simp [hu1,hu2] at hh
    apply mul_left_cancel₀ (hp j)
    linear_combination hh
  let j:Fin 2→J:=fun k=>(Fintype.equivFin J).symm (Fin.castLE hJ k)
  have hj:Function.Injective j:=(Fintype.equivFin J).symm.injective.comp (Fin.castLE_injective hJ)
  have hn:x (j 0)-x (j 1)≠0:=sub_ne_zero.mpr (fun h=>(by decide:(0:Fin 2)≠1) (hj (hx h)))
  have hEq:(1-c)*(x (j 0)-x (j 1))=0:=by linear_combination he (j 0)-he (j 1)
  have hc1:c=1:=(sub_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_right hn)).symm
  exact hz (by have hh:=he (j 0);rw [hc1,one_mul] at hh;linear_combination hh)

set_option pp.fullNames true
#print axioms kernel_line_forces_weight_proportional
#print axioms distinct_root_weights_not_prop
end M3Integration
