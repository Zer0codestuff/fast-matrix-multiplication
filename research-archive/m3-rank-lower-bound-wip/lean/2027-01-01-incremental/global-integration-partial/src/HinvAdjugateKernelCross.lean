import AdjugateKernel
import OffDiagonalConic
import HinvPrimitiveRankOne
import HinvMatrixPolynomial

/-! On a rank-two normal the adjugate gives the unique right
kernel line. Nonzero rank-one normals are recognized by vanishing
adjugate, with an elementary literal pivot. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial
open scoped Matrix BigOperators
variable {F:Type*} [Field F]

theorem matrix_adjugate_zero_outer (M:MatThree F) (hM:M≠0) (h:M.adjugate=0):
    ∃ a b:Fin 3→F,a≠0∧b≠0∧M=Matrix.vecMulVec a b := by
  obtain ⟨p,q,hpq⟩:∃p q:Fin 3,M p q≠0:=by
    by_contra hn
    push Not at hn
    exact hM (Matrix.ext hn)
  let a:=M.col q
  let b:Fin 3→F:=fun j=>M p j/M p q
  refine ⟨a,b,?_,?_,?_⟩
  · intro hz
    exact hpq (congrFun hz p)
  · intro hz
    have hh:=congrFun hz q
    change M p q/M p q=0 at hh
    rw [div_self hpq] at hh
    exact one_ne_zero hh
  · ext i j
    rw [Matrix.vecMulVec_apply]
    change M i j=M i q*(M p j/M p q)
    apply mul_right_cancel₀ hpq
    have hh:=adjugate_zero_minors M h i p j q
    rw [mul_assoc,div_mul_cancel₀ _ hpq]
    exact hh

theorem adjugate_nonzero_kernel_line (M:MatThree F) (hA:M.adjugate≠0)
    (u:Fin 3→F) (hu:u≠0) (hU:M.mulVec u=0):
    M.mulVecLin.ker=F∙u := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr hU)
  · rw [finrank_span_singleton hu]
    have hRank:=adjugate_nonzero_rank_ge_two M hA
    have hdim:=M.mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
    omega

theorem adjugate_kernel_cross (M:MatThree F) (hA:M.adjugate≠0) (hd:M.det=0)
    (u:Fin 3→F) (hu:u≠0) (hU:M.mulVec u=0) :
    ∀i i' j:Fin 3,u i*M.adjugate i' j=u i'*M.adjugate i j := by
  intro i i' j
  have hh:M*M.adjugate=0:=by rw [Matrix.mul_adjugate,hd,zero_smul]
  have hker:M.adjugate.col j∈M.mulVecLin.ker:=by
    apply LinearMap.mem_ker.mpr
    funext p
    have he:=congrFun (congrFun hh p) j
    exact he
  rw [adjugate_nonzero_kernel_line M hA u hu hU] at hker
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hker
  have he(k:Fin 3):M.adjugate k j=c*u k:=(congrFun hc k).symm
  rw [he,he]
  ring

set_option pp.fullNames true
#print axioms matrix_adjugate_zero_outer
#print axioms adjugate_nonzero_kernel_line
#print axioms adjugate_kernel_cross
end M3Integration
