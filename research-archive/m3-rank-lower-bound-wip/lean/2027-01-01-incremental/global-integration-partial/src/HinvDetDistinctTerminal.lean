import HinvAdjugateKernelCross
import HinvAdjugateImageLower

/-! The elementary degree-ten image obstruction for a sextic
normal lying on a containing quadric distinct from the cubic
determinant component, or on a plane with nonzero determinant. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial Module
open scoped Matrix BigOperators
variable {F:Type*} [Field F] [IsAlgClosed F]

theorem binaryVeronese_eval_vector (x:Fin 2→F):
    (fun i=>eval x (binaryVeronese i))=![x 0^2,x 0*x 1,x 1^2] := by
  funext i
  fin_cases i <;> simp [binaryVeronese,map_mul,map_pow]

def SexticKernelData {n:Nat} (M:(Fin n→F)→ₗ[F]MatThree F)
    (k:Fin n→MvPolynomial (Fin 2) F):Prop :=
  ∀ x:Fin 2→F,x≠0→
    let T:=M (fun j=>eval x (k j))
    T.adjugate≠0∧T.det=0∧T.mulVec (fun i=>eval x (binaryVeronese i))=0

theorem sextic_adjugate_lower {n:Nat} (M:(Fin n→F)→ₗ[F]MatThree F)
    (k:Fin n→MvPolynomial (Fin 2) F) (hk:∀i,(k i).IsHomogeneous 6)
    (hK:SexticKernelData M k):
    61≤Module.finrank F (homogeneousImage (affineCurve k) 10) := by
  let P:=(linearMatrixPolynomial M).adjugate
  have hP(i j:Fin 3):(P i j).IsHomogeneous 2:=
    matrixPolynomial_adjugate_homogeneous _ (linearMatrixPolynomial_homogeneous M) i j
  have hAT(i j:Fin 3):(aeval k (P i j)).IsHomogeneous 12:=
    homogeneous_substitution_uniform _ k 2 6 (hP i j) hk
  have hEval(x:Fin 2→F):(P.map (fun p=>eval x (aeval k p)))=(M (fun j=>eval x (k j))).adjugate:=by
    rw [←linearMatrixPolynomial_eval M (fun j=>eval x (k j))]
    -- compare entries after composition of polynomial evaluations.
    rw [←matrixPolynomial_eval_adjugate]
    ext i j
    exact eval_comp_substitution k x _ 
  have hBase(x:Fin 2→F)(hx:x≠0):∃i j,eval x (aeval k (P i j))≠0:=by
    by_contra hn
    push Not at hn
    have hh:(P.map (fun p=>eval x (aeval k p)))=0:=Matrix.ext hn
    rw [hEval] at hh
    exact (hK x hx).1 hh
  have hCross(x:Fin 2→F)(hx:x≠0):∀i i' j,
      eval x (binaryVeronese i)*eval x (aeval k (P i' j))=
        eval x (binaryVeronese i')*eval x (aeval k (P i j)):=by
    let u:Fin 3→F:=fun i=>eval x (binaryVeronese i)
    have hu:u≠0:=by
      obtain ⟨i,hi⟩:=binaryVeronese_basepointFree x hx
      intro hz
      exact hi (congrFun hz i)
    intro i i' j
    have h:=adjugate_kernel_cross _ (hK x hx).1 (hK x hx).2.1 u hu (hK x hx).2.2 i i' j
    change u i*((M (fun j=>eval x (k j))).adjugate i' j)=_ at h
    rw [←hEval] at h
    exact h
  exact adjugate_image_dim_at_least61 k P hP hAT hBase hCross

theorem hinv_quadric_distinct_det_impossible
    (M:(Fin 4→F)→ₗ[F]MatThree F) (k:Fin 4→MvPolynomial (Fin 2) F)
    (hk:∀i,(k i).IsHomogeneous 6) (hK:SexticKernelData M k)
    (Q:MvPolynomial (Fin 4) F) (hQ:Prime Q) (hQdeg:Q.IsHomogeneous 2)
    (hQzero:aeval (affineCurve k) Q=0)
    (hD:(linearMatrixPolynomial M).det≠0)
    (hND:¬Q∣(linearMatrixPolynomial M).det)
    (hDzero:aeval (affineCurve k) (linearMatrixPolynomial M).det=0):False := by
  have hLo:=sextic_adjugate_lower M k hk hK
  have hHi:=homogeneousImage_relation_bound (affineCurve k) hQ hD hND hQdeg
    (matrixPolynomial_det_homogeneous _ (linearMatrixPolynomial_homogeneous M)) hQzero hDzero
  omega

theorem hinv_plane_nonzero_det_impossible
    (M:(Fin 3→F)→ₗ[F]MatThree F) (k:Fin 3→MvPolynomial (Fin 2) F)
    (hk:∀i,(k i).IsHomogeneous 6) (hK:SexticKernelData M k)
    (hD:(linearMatrixPolynomial M).det≠0)
    (hDzero:aeval (affineCurve k) (linearMatrixPolynomial M).det=0):False := by
  have hLo:=sextic_adjugate_lower M k hk hK
  have hHi:=homogeneousImage_plane_relation_bound (affineCurve k) hD
    (matrixPolynomial_det_homogeneous _ (linearMatrixPolynomial_homogeneous M)) hDzero
  omega

set_option pp.fullNames true
#print axioms sextic_adjugate_lower
#print axioms hinv_quadric_distinct_det_impossible
#print axioms hinv_plane_nonzero_det_impossible
end M3Integration
