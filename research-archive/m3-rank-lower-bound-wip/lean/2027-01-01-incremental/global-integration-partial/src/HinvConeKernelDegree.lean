import HinvConeDescent
import HinvHomogeneousCurveSubstitution
import Mathlib.Algebra.MvPolynomial.Funext

/-! All-characteristic polynomial descent on the quadric cone. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem cone_point_lift (x:Fin 4→K) (hx:x 0*x 2=(x 1)^2):
    ∃y:Fin 3→K,∀i,x i=eval y (coneParam (K:=K) i) := by
  by_cases h0:x 0=0
  · have h1:x 1=0:=by
      rw [h0,zero_mul] at hx
      exact (pow_eq_zero_iff (by decide:2≠0)).mp hx.symm
    obtain ⟨b,hb⟩:=IsAlgClosed.exists_pow_nat_eq (x 2) (n:=2) (by decide)
    refine ⟨![0,b,x 3],?_⟩
    intro i
    fin_cases i <;> simp [coneParam,h0,h1,hb]
  · obtain ⟨a,ha⟩:=IsAlgClosed.exists_pow_nat_eq (x 0) (n:=2) (by decide)
    have ha0:a≠0:=by intro hz;apply h0;rw [←ha,hz];simp
    let b:=x 1/a
    refine ⟨![a,b,x 3],?_⟩
    intro i
    fin_cases i
    · simp [coneParam,ha]
    · simp [coneParam,b]
      field_simp
    · simp [coneParam,b]
      apply mul_right_cancel₀ (pow_ne_zero 2 ha0)
      rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero 2 ha0),ha,mul_comm]
      exact hx
    · simp [coneParam]

theorem cone_kernel_degree_impossible
    (u:Fin 3→MvPolynomial (Fin 3) K) (d:Nat)
    (hU:∀i,(u i).IsWeightedHomogeneous coneWeight d)
    (hbase:∀y:Fin 3→K,y≠0→∃i,eval y (u i)≠0)
    (k:Fin 4→MvPolynomial (Fin 2) K) (hK:∀i,(k i).IsHomogeneous 6)
    (hkbase:BinaryBasepointFree k)
    (hcone:∀x:Fin 2→K,eval x (k 0)*eval x (k 2)=(eval x (k 1))^2)
    (hcross:∀ x:Fin 2→K,x≠0→∀y:Fin 3→K,
      (∀i,eval x (k i)=eval y (coneParam i))→∀i j,
      eval y (u i)*eval x (binaryVeronese j)=eval y (u j)*eval x (binaryVeronese i)) : False := by
  obtain ⟨i0,hi0⟩:=hbase ![0,0,1] (by intro hz;have he:=congrFun hz 2;simp at he)
  have heven:=cone_weight_even_of_vertex (u i0) d (hU i0) hi0
  let m:=d/2
  have hd:d=2*m:=by dsimp [m];omega
  have hq(i:Fin 3):∃q:MvPolynomial (Fin 4) K,q.IsHomogeneous m∧aeval (coneParam (K:=K)) q=u i:=
    cone_weighted_descent (u i) m (by rw [←hd];exact hU i)
  choose q hqHom hqeval using hq
  let v:Fin 3→MvPolynomial (Fin 2) K:=fun i=>aeval k (q i)
  have hvHom(i:Fin 3):(v i).IsHomogeneous (6*m):=
    homogeneous_substitution_uniform (q i) k m 6 (hqHom i) hK
  have hLift(x:Fin 2→K)(hx:x≠0):∃ y:Fin 3→K,y≠0∧(∀i,eval x (k i)=eval y (coneParam i)):=
    by
      obtain ⟨y,hy⟩:=cone_point_lift (fun i=>eval x (k i)) (hcone x)
      refine ⟨y,?_,hy⟩
      intro hz
      obtain ⟨i,hi⟩:=hkbase x hx
      have he:=hy i
      rw [hz] at he
      fin_cases i <;> simp [coneParam] at he <;> exact hi he
  have hvEval(x:Fin 2→K)(y:Fin 3→K)(hy:∀i,eval x (k i)=eval y (coneParam i))(i:Fin 3):
      eval x (v i)=eval y (u i):=by
    change eval x (aeval k (q i))=_
    rw [eval_comp_substitution,←hqeval i,eval_comp_substitution]
    rw [show (fun i=>eval x (k i))=(fun i=>eval y (coneParam i)) from funext hy]
  have hvbase:BinaryBasepointFree v:=by
    intro x hx
    obtain ⟨y,hy0,hy⟩:=hLift x hx
    obtain ⟨i,hi⟩:=hbase y hy0
    exact ⟨i,by rw [hvEval x y hy];exact hi⟩
  have hpoly(i j:Fin 3):v i*binaryVeronese j=v j*binaryVeronese i:=by
    apply MvPolynomial.funext
    intro x
    simp only [map_mul]
    by_cases hx:x=0
    · have hzero(j:Fin 3):eval x (binaryVeronese j)=0:=by rw [hx];fin_cases j <;> simp [binaryVeronese]
      rw [hzero,hzero,mul_zero,mul_zero]
    · obtain ⟨y,hy0,hy⟩:=hLift x hx
      rw [hvEval x y hy,hvEval x y hy]
      exact hcross x hx y hy i j
  have hdeg:=binaryVeronese_degree_rigid v (6*m) hvbase hvHom hpoly
  omega

set_option pp.fullNames true
#print axioms cone_point_lift
#print axioms cone_kernel_degree_impossible
end M3Integration
