import HinvPrimitiveKernelFamily
import HinvDetDistinctTerminal
import HinvPlaneKernelDegree

/-! The plane case where the determinant vanishes identically.
The primitive adjugate column is a genuinely homogeneous,
basepoint-free kernel map, contradicting the degree-two pullback. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial
open scoped Matrix BigOperators
variable {F:Type*} [Field F] [IsAlgClosed F]

theorem hinv_plane_constant_rank_impossible
    (M:(Fin 3→F)→ₗ[F]MatThree F) (k:Fin 3→MvPolynomial (Fin 2) F)
    (hk:∀i,(k i).IsHomogeneous 6) (hbase:BinaryBasepointFree k)
    (hK:SexticKernelData M k)
    (hD:(linearMatrixPolynomial M).det=0)
    (hA:∀x:Fin 3→F,x≠0→(M x).adjugate≠0):False := by
  let P:=linearMatrixPolynomial M
  have hP:∀i j,(P i j).IsWeightedHomogeneous (1:Fin 3→Nat) 1:=
    linearMatrixPolynomial_homogeneous M
  have hAdj:P.adjugate≠0:=by
    intro hz
    have hh:=congrArg (fun A:MatThree (MvPolynomial (Fin 3) F)=>A.map (eval (![1,0,0]:Fin 3→F))) hz
    rw [matrixPolynomial_eval_adjugate,linearMatrixPolynomial_eval] at hh
    exact hA ![1,0,0] (by intro h0;have h1:=congrFun h0 0;simp at h1)
      (by simpa using hh)
  obtain ⟨u,v,d,e,hu,hv,hprim,hde,hU,hV,hUV⟩:=polynomial_primitive_kernel_family P (1:Fin 3→Nat) 1 hP hD hAdj
  have hU':∀x:Fin 3→F,x≠0→∃i,eval x (u i)≠0:=by
    intro x hx
    have he:(P.map (eval x)).adjugate≠0:=by rw [linearMatrixPolynomial_eval];exact hA x hx
    have hz: (fun i=>eval x (u i))≠0:=(evaluated_kernel_vector P hD u v hUV x he).1
    exact M3Pointcap.exists_nonzero_coord hz
  have hCross(x:Fin 2→F)(hx:x≠0):∀i j,
      eval (fun q=>eval x (k q)) (u i)*eval x (binaryVeronese j)=
      eval (fun q=>eval x (k q)) (u j)*eval x (binaryVeronese i):=by
    let y:Fin 3→F:=fun q=>eval x (k q)
    let w:Fin 3→F:=fun q=>eval x (binaryVeronese q)
    have hw:w≠0:=by
      obtain ⟨i,hi⟩:=binaryVeronese_basepointFree x hx
      intro hz
      exact hi (congrFun hz i)
    have hAdj':(P.map (eval y)).adjugate≠0:=by
      rw [linearMatrixPolynomial_eval]
      exact (hK x hx).1
    have hKer:(P.map (eval y)).mulVec w=0:=by
      rw [linearMatrixPolynomial_eval]
      exact (hK x hx).2.2
    exact evaluated_kernel_cross P hD u v hUV y hAdj' w hw hKer
  exact plane_kernel_degree_impossible u d hU hU' k hk hbase hCross

theorem hinv_plane_terminal
    (M:(Fin 3→F)→ₗ[F]MatThree F) (k:Fin 3→MvPolynomial (Fin 2) F)
    (hk:∀i,(k i).IsHomogeneous 6) (hbase:BinaryBasepointFree k)
    (hK:SexticKernelData M k)
    (hDzero:aeval (affineCurve k) (linearMatrixPolynomial M).det=0)
    (hA:∀x:Fin 3→F,x≠0→(M x).det=0→(M x).adjugate≠0):False := by
  by_cases hd:(linearMatrixPolynomial M).det=0
  · apply hinv_plane_constant_rank_impossible M k hk hbase hK hd
    intro x hx
    apply hA x hx
    rw [←linearMatrixPolynomial_eval M x]
    change ((eval x).mapMatrix (linearMatrixPolynomial M)).det=0
    rw [←RingHom.map_det,hd,map_zero]
  · exact hinv_plane_nonzero_det_impossible M k hk hK hd hDzero

set_option pp.fullNames true
#print axioms hinv_plane_constant_rank_impossible
#print axioms hinv_plane_terminal
end M3Integration
