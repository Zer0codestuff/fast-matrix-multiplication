import HinvHomogeneousCurveSubstitution
import Mathlib.Algebra.MvPolynomial.Funext

/-! A basepoint-free kernel map from a plane cannot restrict to a
degree-two kernel along a degree-six projective binary curve. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem plane_kernel_degree_impossible
    (u:Fin 3→MvPolynomial (Fin 3) K) (d:Nat)
    (hU:∀i,(u i).IsHomogeneous d)
    (hbase:∀y:Fin 3→K,y≠0→∃i,eval y (u i)≠0)
    (k:Fin 3→MvPolynomial (Fin 2) K) (hK:∀i,(k i).IsHomogeneous 6)
    (hkbase:BinaryBasepointFree k)
    (hcross:∀ x:Fin 2→K,x≠0→∀i j,
      eval (fun q=>eval x (k q)) (u i)*eval x (binaryVeronese j)=
      eval (fun q=>eval x (k q)) (u j)*eval x (binaryVeronese i)) : False := by
  let v:Fin 3→MvPolynomial (Fin 2) K:=fun i=>aeval k (u i)
  have hvHom(i:Fin 3):(v i).IsHomogeneous (6*d):=
    homogeneous_substitution_uniform (u i) k d 6 (hU i) hK
  have hvbase:BinaryBasepointFree v:=by
    intro x hx
    have hk0:(fun q=>eval x (k q))≠0:=by
      obtain ⟨i,hi⟩:=hkbase x hx
      intro hz
      exact hi (congrFun hz i)
    obtain ⟨i,hi⟩:=hbase _ hk0
    exact ⟨i,by change eval x (aeval k (u i))≠0;rw [eval_comp_substitution];exact hi⟩
  have hpoly(i j:Fin 3):v i*binaryVeronese j=v j*binaryVeronese i:=by
    apply MvPolynomial.funext
    intro x
    simp only [map_mul]
    by_cases hx:x=0
    · have hzero(j:Fin 3):eval x (binaryVeronese j)=0:=by rw [hx];fin_cases j <;> simp [binaryVeronese]
      rw [hzero,hzero,mul_zero,mul_zero]
    · change eval x (aeval k (u i))*_ = eval x (aeval k (u j))*_
      rw [eval_comp_substitution,eval_comp_substitution]
      exact hcross x hx i j
  have hdeg:=binaryVeronese_degree_rigid v (6*d) hvbase hvHom hpoly
  omega

set_option pp.fullNames true
#print axioms plane_kernel_degree_impossible
end M3Integration
