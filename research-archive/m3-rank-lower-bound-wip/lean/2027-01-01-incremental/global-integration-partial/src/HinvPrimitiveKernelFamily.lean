import FoundationIntegration
import HinvWeightedPrimitiveVector
import HinvAdjugateKernelCross
import HinvWeightedSubstitution

/-! A polynomial matrix family with identically zero determinant
has a primitive polynomial right-kernel column. All weight degrees
and basepoint guards follow from its actual adjugate. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial
open scoped Matrix BigOperators
variable {F X:Type*} [Field F] [Fintype X]

theorem weighted_adjugate_homogeneous (M:MatThree (MvPolynomial X F))
    (w:X→Nat) (d:Nat) (hM:∀i j,(M i j).IsWeightedHomogeneous w d) (i j:Fin 3):
    (M.adjugate i j).IsWeightedHomogeneous w (d+d) := by
  obtain ⟨a,b,c,e,f,g,h,k,he⟩:=adjugate_entry_difference M i j
  rw [he]
  exact ((hM a b).mul (hM c e)).sub ((hM f g).mul (hM h k))

theorem polynomial_primitive_kernel_family (M:MatThree (MvPolynomial X F))
    (w:X→Nat) (d:Nat) (hM:∀i j,(M i j).IsWeightedHomogeneous w d)
    (hDet:M.det=0) (hAdj:M.adjugate≠0):
    ∃ (u v:Fin 3→MvPolynomial X F) (a b:Nat),
      u≠0∧v≠0∧PrimitiveVector u∧a+b=d+d∧
      (∀i,(u i).IsWeightedHomogeneous w a)∧
      (∀j,(v j).IsWeightedHomogeneous w b)∧∀i j,M.adjugate i j=u i*v j := by
  have hh:M.adjugate.adjugate=0:=by
    rw [Matrix.adjugate_adjugate _ (by decide),hDet]
    simp
  have hm:∀i i' j j',M.adjugate i j*M.adjugate i' j'=
      M.adjugate i' j*M.adjugate i j':=fun i i' j j'=>by
    rw [adjugate_zero_minors M.adjugate hh i i' j j',mul_comm]
  exact weighted_primitive_rankOne_columns w M.adjugate hAdj (d+d) hm
    (weighted_adjugate_homogeneous M w d hM)

theorem evaluated_kernel_vector (M:MatThree (MvPolynomial X F))
    (hDet:M.det=0) (u v:Fin 3→MvPolynomial X F)
    (hUV:∀i j,M.adjugate i j=u i*v j) (x:X→F)
    (hAdj:(M.map (eval x)).adjugate≠0):
    let U:Fin 3→F:=fun i=>eval x (u i)
    U≠0∧(M.map (eval x)).mulVec U=0 := by
  let U:Fin 3→F:=fun i=>eval x (u i)
  let V:Fin 3→F:=fun i=>eval x (v i)
  let T:=M.map (eval x)
  have he:T.adjugate=Matrix.vecMulVec U V:=by
    rw [←matrixPolynomial_eval_adjugate M x]
    ext i j
    simp [hUV,U,V,Matrix.vecMulVec_apply]
  have hU:U≠0:=by intro hz;apply hAdj;rw [he,hz,Matrix.zero_vecMulVec]
  have hV:V≠0:=by intro hz;apply hAdj;rw [he,hz,Matrix.vecMulVec_zero]
  have hd:T.det=0:=by
    change ((eval x).mapMatrix M).det=0
    rw [←RingHom.map_det,hDet,map_zero]
  have hh:T*T.adjugate=0:=by rw [Matrix.mul_adjugate,hd,zero_smul]
  rw [he,Matrix.mul_vecMulVec] at hh
  obtain ⟨j,hj⟩:∃j,V j≠0:=by
    by_contra hn
    push Not at hn
    exact hV (funext hn)
  refine ⟨hU,?_⟩
  funext i
  have h:=congrFun (congrFun hh i) j
  change T.mulVec U i*V j=0 at h
  exact (mul_eq_zero.mp h).resolve_right hj

theorem evaluated_kernel_cross (M:MatThree (MvPolynomial X F))
    (hDet:M.det=0) (u v:Fin 3→MvPolynomial X F)
    (hUV:∀i j,M.adjugate i j=u i*v j) (x:X→F)
    (hAdj:(M.map (eval x)).adjugate≠0) (w:Fin 3→F) (hw:w≠0)
    (hW:(M.map (eval x)).mulVec w=0) :
    ∀i j,eval x (u i)*w j=eval x (u j)*w i := by
  let U:Fin 3→F:=fun i=>eval x (u i)
  have hU:=evaluated_kernel_vector M hDet u v hUV x hAdj
  have hz:U∈(M.map (eval x)).mulVecLin.ker:=LinearMap.mem_ker.mpr hU.2
  rw [adjugate_nonzero_kernel_line _ hAdj w hw hW] at hz
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hz
  intro i j
  change U i*w j=U j*w i
  rw [←hc]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

set_option pp.fullNames true
#print axioms weighted_adjugate_homogeneous
#print axioms polynomial_primitive_kernel_family
#print axioms evaluated_kernel_vector
#print axioms evaluated_kernel_cross
end M3Integration
