import HinvQuadricFactor
import MovingResponseFrame

/-! The determinant of a linear response family of image dimension
at most two is a split binary quadratic over an algebraically
closed field. Its pullback to the integral sextic parameter gives
a nonzero linear relation. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial Module
open scoped Matrix BigOperators
variable {F X Y:Type*} [Field F] [IsAlgClosed F]

theorem binary_quadratic_split (a b c:F):
    ∃u v:Fin 2→F,∀s t:F,
      a*s^2+b*s*t+c*t^2=(u 0*s+u 1*t)*(v 0*s+v 1*t) := by
  by_cases ha:a=0
  · refine ⟨![0,1],![b,c],?_⟩
    intro s t
    simp [ha]
    ring
  · let p:Polynomial F:=Polynomial.C a*Polynomial.X^2+Polynomial.C b*Polynomial.X+Polynomial.C c
    have hc:p.coeff 2=a:=by simp [p,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X]
    have hp:p.degree≠0:=by
      intro hz
      have hh:=Polynomial.le_degree_of_ne_zero (show p.coeff 2≠0 by rw [hc];exact ha)
      rw [hz] at hh
      exact (by decide:¬(2:WithBot Nat)≤0) hh
    obtain ⟨r,hr⟩:=IsAlgClosed.exists_root p hp
    let r':F:= -b/a-r
    have hrel:a*r*r'=c:=by
      have hh:a*r^2+b*r+c=0:=by
        change p.eval r=0 at hr
        simpa [p] using hr
      dsimp [r']
      field_simp [ha]
      linear_combination -hh
    have hs:a*(r+r')= -b:=by dsimp [r'];field_simp [ha];ring
    refine ⟨![a,-a*r],![1,-r'],?_⟩
    intro s t
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.tail_cons,Matrix.zero_empty]
    linear_combination s*t*hs-t^2*hrel

variable [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y] [Module.Finite F Y]

theorem linear_map_range_le_two_decompose (R:X→ₗ[F]Y) (hR:Module.finrank F R.range≤2):
    ∃(A B:Y)(l m:X→ₗ[F]F),∀x,R x=l x • A+m x • B := by
  let d:=Module.finrank F R.range
  let b:=Module.finBasis F R.range
  let c:X→ₗ[F](Fin d→F):=b.equivFun.toLinearMap.comp R.rangeRestrict
  let A:Y:=if h:0<d then (b ⟨0,h⟩).val else 0
  let B:Y:=if h:1<d then (b ⟨1,h⟩).val else 0
  let l:X→ₗ[F]F:=if h:0<d then (LinearMap.proj ⟨0,h⟩).comp c else 0
  let m:X→ₗ[F]F:=if h:1<d then (LinearMap.proj ⟨1,h⟩).comp c else 0
  refine ⟨A,B,l,m,?_⟩
  intro x
  have hh:∑j:Fin d,c x j • (b j).val=R x:=by
    have he:=congrArg (fun y:R.range=>y.val) (b.sum_repr (R.rangeRestrict x))
    simp only [Submodule.coe_sum,Submodule.coe_smul] at he
    change (∑j:Fin d,(b.repr (R.rangeRestrict x) j) • (b j).val)=R x at he
    simpa only [c,LinearMap.comp_apply,LinearEquiv.coe_coe,Basis.equivFun_apply] using he
  have hd:d=0∨d=1∨d=2:=by omega
  rcases hd with hd|hd|hd
  · have hs:∑j:Fin d,c x j • (b j).val=0:=by
      haveI:IsEmpty (Fin d):=by rw [hd];infer_instance
      simp
    rw [hs] at hh
    rw [←hh]
    simp [A,B,l,m,hd]
  · have huniv:(Finset.univ:Finset (Fin d))={⟨0,by omega⟩}:=by
      ext i
      simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
      exact Fin.ext (by omega)
    rw [huniv,Finset.sum_singleton] at hh
    rw [←hh]
    simp [A,B,l,m,show 0<d by omega,show ¬1<d by omega]
  · let j0:Fin d:=⟨0,by omega⟩
    let j1:Fin d:=⟨1,by omega⟩
    have huniv:(Finset.univ:Finset (Fin d))={j0,j1}:=by
      ext i
      have hi:i=j0∨i=j1:=by
        rcases (show i.val=0∨i.val=1 by omega) with h|h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      simpa using hi
    have hne:j0≠j1:=by intro he;have hh:=congrArg Fin.val he;change (0:Nat)=1 at hh;omega
    rw [huniv,Finset.sum_pair hne] at hh
    rw [←hh]
    simp [A,B,l,m,show 0<d by omega,show 1<d by omega,j0,j1]

theorem binary_response_det_factor (A B:Matrix (Fin 2) (Fin 2) F):
    ∃u v:Fin 2→F,∀s t:F,(s • A+t • B).det=
      (u 0*s+u 1*t)*(v 0*s+v 1*t) := by
  let c:=A 0 0*B 1 1+B 0 0*A 1 1-A 0 1*B 1 0-B 0 1*A 1 0
  obtain ⟨u,v,h⟩:=binary_quadratic_split A.det c B.det
  refine ⟨u,v,?_⟩
  intro s t
  rw [←h]
  simp [Matrix.det_fin_two,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,c]
  ring

set_option pp.fullNames true
#print axioms binary_quadratic_split
#print axioms linear_map_range_le_two_decompose
#print axioms binary_response_det_factor
end M3Integration
