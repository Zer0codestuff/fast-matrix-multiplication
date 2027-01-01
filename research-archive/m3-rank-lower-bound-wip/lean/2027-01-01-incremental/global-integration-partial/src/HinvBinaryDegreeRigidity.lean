import HinvBinaryHomogeneousRoot

/-! Primitive homogeneous coordinates for a projective morphism from the
binary projective line have an intrinsic degree; proportional
basepoint-free coordinates cannot change it. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

def BinaryBasepointFree (u:I→MvPolynomial (Fin 2) K):Prop :=
  ∀x:Fin 2→K,x≠0→∃i,MvPolynomial.eval x (u i)≠0

theorem binary_basepointfree_nonzero (u:I→MvPolynomial (Fin 2) K)
    (hu:BinaryBasepointFree u):u≠0 := by
  intro hz
  obtain ⟨i,hi⟩:=hu ![1,0] (by intro he;have h0:=congrFun he 0;simp at h0)
  rw [hz] at hi
  exact hi (map_zero _)

theorem unit_totalDegree_zero {X:Type*} {p:MvPolynomial X K} (hp:IsUnit p) :
    p.totalDegree=0 := by
  obtain ⟨u,rfl⟩:=hp
  have h0:(u: MvPolynomial X K)≠0:=Units.ne_zero _
  have h1:((u⁻¹:Units (MvPolynomial X K)):MvPolynomial X K)≠0:=Units.ne_zero _
  have hh:=totalDegree_mul_of_isDomain h0 h1
  have hprod:(u:MvPolynomial X K)*(↑u⁻¹:MvPolynomial X K)=1:=by simp
  rw [hprod,totalDegree_one] at hh
  omega

theorem binary_homogeneous_projective_degree
    (u v:I→MvPolynomial (Fin 2) K) (a b:Nat)
    (hu:BinaryBasepointFree u) (hv:BinaryBasepointFree v)
    (huHom:∀i,(u i).IsHomogeneous a) (hvHom:∀i,(v i).IsHomogeneous b)
    (hcross:∀i j,u i*v j=u j*v i) : a=b := by
  have hu0:=binary_basepointfree_nonzero u hu
  have hpu:=binary_basepointfree_primitive u a huHom hu
  have hpv:=binary_basepointfree_primitive v b hvHom hv
  obtain ⟨c,hc,he⟩:=primitiveVector_unique u v hu0 hpu hpv hcross
  obtain ⟨i,hi⟩:=hu ![1,0] (by intro he;have h0:=congrFun he 0;simp at h0)
  have hi0:u i≠0:=by intro hz;exact hi (by rw [hz,map_zero])
  have hj0:v i≠0:=by rw [he];exact mul_ne_zero hc.ne_zero hi0
  have hdeg:=(hvHom i).totalDegree hj0
  rw [he,totalDegree_mul_of_isDomain hc.ne_zero hi0,unit_totalDegree_zero hc,zero_add,
    (huHom i).totalDegree hi0] at hdeg
  exact hdeg

def binaryVeronese : Fin 3→MvPolynomial (Fin 2) K :=
  ![MvPolynomial.X 0^2,MvPolynomial.X 0*MvPolynomial.X 1,MvPolynomial.X 1^2]

theorem binaryVeronese_homogeneous (i:Fin 3):
    (binaryVeronese (K:=K) i).IsHomogeneous 2 := by
  fin_cases i
  · exact (isHomogeneous_X K (0:Fin 2)).pow 2
  · exact (isHomogeneous_X K (0:Fin 2)).mul (isHomogeneous_X K (1:Fin 2))
  · exact (isHomogeneous_X K (1:Fin 2)).pow 2

theorem binaryVeronese_basepointFree:BinaryBasepointFree (binaryVeronese (K:=K)) := by
  intro x hx
  by_cases h0:x 0=0
  · have h1:x 1≠0:=by intro hz;apply hx;funext i;fin_cases i <;> assumption
    refine ⟨2,?_⟩
    simpa [binaryVeronese] using pow_ne_zero 2 h1
  · refine ⟨0,?_⟩
    simpa [binaryVeronese] using pow_ne_zero 2 h0

theorem binaryVeronese_degree_rigid
    (u:Fin 3→MvPolynomial (Fin 2) K) (d:Nat)
    (hu:BinaryBasepointFree u) (hHom:∀i,(u i).IsHomogeneous d)
    (hcross:∀i j,u i*binaryVeronese (K:=K) j=u j*binaryVeronese (K:=K) i):
    d=2 :=
  binary_homogeneous_projective_degree u binaryVeronese d 2 hu binaryVeronese_basepointFree
    hHom binaryVeronese_homogeneous hcross

set_option pp.fullNames true
#print axioms binary_basepointfree_nonzero
#print axioms unit_totalDegree_zero
#print axioms binary_homogeneous_projective_degree
#print axioms binaryVeronese_homogeneous
#print axioms binaryVeronese_basepointFree
#print axioms binaryVeronese_degree_rigid
end M3Integration
