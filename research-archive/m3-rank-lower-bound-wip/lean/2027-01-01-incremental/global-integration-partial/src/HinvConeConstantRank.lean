import HinvPlaneConstantRank
import HinvConeKernelDegree

/-! On the standard irreducible cone, pull the linear matrix
family back to the weighted affine coordinates (a,b,z).
Identically singular rank-two fibres yield a primitive weighted
kernel map and the cone degree obstruction. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial
open scoped Matrix BigOperators
variable {F:Type*} [Field F] [IsAlgClosed F]

theorem coneParam_weighted (i:Fin 4):
    (coneParam (K:=F) i).IsWeightedHomogeneous coneWeight 2 := by
  have h0:(MvPolynomial.X (0:Fin 3):MvPolynomial (Fin 3) F).IsWeightedHomogeneous coneWeight 1:=by
    simpa [coneWeight] using (isWeightedHomogeneous_X (R:=F) coneWeight (0:Fin 3))
  have h1:(MvPolynomial.X (1:Fin 3):MvPolynomial (Fin 3) F).IsWeightedHomogeneous coneWeight 1:=by
    simpa [coneWeight] using (isWeightedHomogeneous_X (R:=F) coneWeight (1:Fin 3))
  have h2:(MvPolynomial.X (2:Fin 3):MvPolynomial (Fin 3) F).IsWeightedHomogeneous coneWeight 2:=by
    simpa [coneWeight] using (isWeightedHomogeneous_X (R:=F) coneWeight (2:Fin 3))
  fin_cases i
  · exact h0.pow 2
  · exact h0.mul h1
  · exact h1.pow 2
  · exact h2

theorem coneParam_eval_nonzero (y:Fin 3→F) (hy:y≠0):
    (fun i=>eval y (coneParam i))≠0 := by
  intro hz
  have h0:=congrFun hz 0
  have h1:=congrFun hz 2
  have h2:=congrFun hz 3
  apply hy
  funext i
  fin_cases i
  · exact (pow_eq_zero_iff (by decide:2≠0)).mp (by simpa [coneParam] using h0: y 0^2=0)
  · exact (pow_eq_zero_iff (by decide:2≠0)).mp (by simpa [coneParam] using h1: y 1^2=0)
  · simpa [coneParam] using h2

theorem coneParam_eval_relation (y:Fin 3→F):
    eval y (coneParam 0)*eval y (coneParam 2)=(eval y (coneParam 1))^2 := by
  simp [coneParam]
  ring

def coneMatrixFamily (M:(Fin 4→F)→ₗ[F]MatThree F):MatThree (MvPolynomial (Fin 3) F):=
  (linearMatrixPolynomial M).map (aeval (coneParam (K:=F)))

theorem coneMatrix_eval (M:(Fin 4→F)→ₗ[F]MatThree F) (y:Fin 3→F):
    (coneMatrixFamily M).map (eval y)=M (fun j=>eval y (coneParam j)) := by
  rw [←linearMatrixPolynomial_eval M (fun j=>eval y (coneParam j))]
  ext i j
  exact eval_comp_substitution coneParam y _

theorem coneMatrix_weighted (M:(Fin 4→F)→ₗ[F]MatThree F) (i j:Fin 3):
    (coneMatrixFamily M i j).IsWeightedHomogeneous coneWeight 2 := by
  simp only [coneMatrixFamily,Matrix.map_apply,linearMatrixPolynomial,map_sum,map_mul,aeval_C,aeval_X,MvPolynomial.algebraMap_eq]
  exact IsWeightedHomogeneous.sum Finset.univ _ _ (fun p _=>(coneParam_weighted p).C_mul _)

theorem hinv_cone_constant_rank_impossible
    (M:(Fin 4→F)→ₗ[F]MatThree F) (k:Fin 4→MvPolynomial (Fin 2) F)
    (hk:∀i,(k i).IsHomogeneous 6) (hbase:BinaryBasepointFree k)
    (hK:SexticKernelData M k)
    (hcone:∀x:Fin 2→F,eval x (k 0)*eval x (k 2)=(eval x (k 1))^2)
    (hD:(coneMatrixFamily M).det=0)
    (hA:∀y:Fin 4→F,y≠0→y 0*y 2=(y 1)^2→(M y).adjugate≠0):False := by
  let P:=coneMatrixFamily M
  have hP(y:Fin 3→F)(hy:y≠0):(P.map (eval y)).adjugate≠0:=by
    rw [coneMatrix_eval]
    exact hA _ (coneParam_eval_nonzero y hy) (coneParam_eval_relation y)
  have hAdj:P.adjugate≠0:=by
    intro hz
    have he:=congrArg (fun A:MatThree (MvPolynomial (Fin 3) F)=>A.map (eval (![0,0,1]:Fin 3→F))) hz
    rw [matrixPolynomial_eval_adjugate] at he
    exact hP ![0,0,1] (by intro h0;have h1:=congrFun h0 2;simp at h1)
      (by simpa using he)
  obtain ⟨u,v,a,b,hu,hv,hprim,hab,hU,hV,hUV⟩:=polynomial_primitive_kernel_family P coneWeight 2
    (coneMatrix_weighted M) hD hAdj
  have hUbase(y:Fin 3→F)(hy:y≠0):∃i,eval y (u i)≠0:=
    M3Pointcap.exists_nonzero_coord (evaluated_kernel_vector P hD u v hUV y (hP y hy)).1
  have hCross(x:Fin 2→F)(hx:x≠0)(y:Fin 3→F)
      (hy:∀i,eval x (k i)=eval y (coneParam i)):∀i j,
      eval y (u i)*eval x (binaryVeronese j)=eval y (u j)*eval x (binaryVeronese i):=by
    let w:Fin 3→F:=fun j=>eval x (binaryVeronese j)
    have hw:w≠0:=by
      obtain ⟨i,hi⟩:=binaryVeronese_basepointFree x hx
      intro hz
      exact hi (congrFun hz i)
    have he:(P.map (eval y))=M (fun j=>eval x (k j)):=by
      rw [coneMatrix_eval]
      congr 1
      funext j
      exact (hy j).symm
    have hAdj':(P.map (eval y)).adjugate≠0:=by rw [he];exact (hK x hx).1
    have hKer:(P.map (eval y)).mulVec w=0:=by rw [he];exact (hK x hx).2.2
    exact evaluated_kernel_cross P hD u v hUV y hAdj' w hw hKer
  exact cone_kernel_degree_impossible u a hU hUbase k hk hbase hcone hCross

set_option pp.fullNames true
#print axioms coneParam_weighted
#print axioms coneMatrix_weighted
#print axioms hinv_cone_constant_rank_impossible
end M3Integration
