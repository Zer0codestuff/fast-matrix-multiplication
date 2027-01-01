import FourFixedLowAssignment
import SymbolicFixedConicLiteral
import FiveAffineConicCoefficients

/-! Geometry of the pencil through three coordinate points and
their sum. Invertible pullback of a smooth conic makes both pencil
coefficients nonzero. Its common base locus consists of only the
four fixed rays, in every characteristic. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms M3NoConic MvPolynomial
open scoped Matrix BigOperators
variable {F:Type*} [Field F]

def fourPointPencil0 (x:Fin 3→F):=x 1*(x 0-x 2)
def fourPointPencil1 (x:Fin 3→F):=x 2*(x 0-x 1)

def fourPointRay (F:Type*) [Field F] (i:Fin 4):Fin 3→F:=
  ![![1,0,0],![0,1,0],![0,0,1],![1,1,1]] i

theorem four_axis_quadric_pencil (c:Fin 6→F) (h:∀j:Fin 4,quad c (fourPointRay F j)=0):
    ∀x:Fin 3→F,quad c x=c 3*fourPointPencil0 x+c 4*fourPointPencil1 x := by
  have h0:c 0=0:=by simpa [quad,fourPointRay] using h 0
  have h1:c 1=0:=by simpa [quad,fourPointRay] using h 1
  have h2:c 2=0:=by simpa [quad,fourPointRay] using h 2
  have h3:c 3+c 4+c 5=0:=by simpa [quad,fourPointRay,h0,h1,h2] using h 3
  intro x
  simp [quad,h0,h1,h2,fourPointPencil0,fourPointPencil1]
  linear_combination x 1*x 2*h3

theorem smooth_four_point_coefficients (A:MatThree F) (hA:A.det≠0) (c:Fin 6→F)
    (h:∀j:Fin 4,quad c (fourPointRay F j)=0)
    (hGauge:∀x,quad c x=conicEquation (A.mulVec x)) : c 3≠0∧c 4≠0 := by
  have hP:=four_axis_quadric_pencil c h
  have hAi:=Matrix.mulVec_injective_of_det_ne_zero hA
  have hLin(x y:Fin 3→F)(hx:x≠0)(hy:y∉F∙x)
      (h0:quad c x=0)(h1:quad c y=0)(h2:quad c (x+y)=0):False:=by
    have hx':A.mulVec x≠0:=by intro hz;exact hx (hAi (hz.trans (Matrix.mulVec_zero A).symm))
    rw [hGauge] at h0 h1 h2
    rw [Matrix.mulVec_add] at h2
    obtain ⟨z,hz⟩:=Submodule.mem_span_singleton.mp (conic_two_sum_same_ray _ _ hx' h0 h1 h2)
    apply hy
    exact Submodule.mem_span_singleton.mpr ⟨z,hAi (by simpa [Matrix.mulVec_smul] using hz)⟩
  constructor
  · intro hz
    let x:Fin 3→F:=![1,0,0]
    let y:Fin 3→F:=![0,1,0]
    apply hLin x y (by intro h;have hh:=congrFun h 0;simp [x] at hh)
      (by intro hm;obtain ⟨z,he⟩:=Submodule.mem_span_singleton.mp hm;have hh:=congrFun he 1;simp [x,y,Pi.smul_apply,smul_eq_mul] at hh) <;>
      rw [hP,hz] <;> simp [fourPointPencil0,fourPointPencil1,x,y,Pi.add_apply]
  · intro hz
    let x:Fin 3→F:=![1,0,0]
    let y:Fin 3→F:=![0,0,1]
    apply hLin x y (by intro h;have hh:=congrFun h 0;simp [x] at hh)
      (by intro hm;obtain ⟨z,he⟩:=Submodule.mem_span_singleton.mp hm;have hh:=congrFun he 2;simp [x,y,Pi.smul_apply,smul_eq_mul] at hh) <;>
      rw [hP,hz] <;> simp [fourPointPencil0,fourPointPencil1,x,y,Pi.add_apply]

theorem four_point_common_base_rays (x:Fin 3→F)
    (h0:fourPointPencil0 x=0) (h1:fourPointPencil1 x=0):∃j:Fin 4,∃s:F,x=s • fourPointRay F j := by
  by_cases hy:x 1=0
  · by_cases hz:x 2=0
    · exact ⟨0,x 0,by funext p;fin_cases p <;> simp [fourPointRay,Pi.smul_apply,smul_eq_mul,hy,hz]⟩
    · have hx:x 0=0:=by have hh:=h1;rw [fourPointPencil1,hy,sub_zero] at hh;exact (mul_eq_zero.mp hh).resolve_left hz
      exact ⟨2,x 2,by funext p;fin_cases p <;> simp [fourPointRay,Pi.smul_apply,smul_eq_mul,hy,hx]⟩
  · by_cases hz:x 2=0
    · have hx:x 0=0:=by have hh:=h0;rw [fourPointPencil0,hz,sub_zero] at hh;exact (mul_eq_zero.mp hh).resolve_left hy
      exact ⟨1,x 1,by funext p;fin_cases p <;> simp [fourPointRay,Pi.smul_apply,smul_eq_mul,hz,hx]⟩
    · have hxz:x 0=x 2:=sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hy)
      have hxy:x 0=x 1:=sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hz)
      exact ⟨3,x 0,by funext p;fin_cases p <;> simp [fourPointRay,Pi.smul_apply,smul_eq_mul,←hxz,←hxy]⟩

variable {K:Type*} [Field K] [IsAlgClosed K]

theorem fixed_ray_symbolic_matrix_outer (U:MatThree K) (a:Fin 3→K) (ha:a≠0)
    (s:SourceField K) (h:(U.map (sourceEmbedding K)).mulVec (symbolicSource K)=s • sourceConstVec a):
    ∃b:Fin 3→K,U=Matrix.vecMulVec a b := by
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord ha
  let b:Fin 3→K:=fun j=>U p j/a p
  refine ⟨b,?_⟩
  ext q j
  let ell:Fin 3→K:=fun j=>a p*U q j-a q*U p j
  have hEll:ell=0:=by
    by_contra hn
    apply symbolicSource_dot_fixed_nonzero ell hn
    have hq:=congrFun h q
    have hp':=congrFun h p
    change dotProduct (sourceConstVec (fun j=>U q j)) (symbolicSource K)=s*sourceEmbedding K (a q) at hq
    change dotProduct (sourceConstVec (fun j=>U p j)) (symbolicSource K)=s*sourceEmbedding K (a p) at hp'
    have he:sourceConstVec ell=sourceEmbedding K (a p) • sourceConstVec (fun j=>U q j)-
      sourceEmbedding K (a q) • sourceConstVec (fun j=>U p j):=by
      funext j;simp [ell,sourceConstVec,Pi.smul_apply,smul_eq_mul,map_sub,map_mul]
    rw [he,sub_dotProduct,smul_dotProduct,smul_dotProduct,hq,hp',smul_eq_mul,smul_eq_mul]
    ring
  have hh:=congrFun hEll j
  change a p*U q j-a q*U p j=0 at hh
  change U q j=a q*(U p j/a p)
  field_simp [hp]
  linear_combination hh

set_option pp.fullNames true
#print axioms four_axis_quadric_pencil
#print axioms smooth_four_point_coefficients
#print axioms four_point_common_base_rays
#print axioms fixed_ray_symbolic_matrix_outer
end M3Integration
