import QuadraticAdjugate
import Mathlib.LinearAlgebra.Matrix.Rank

/-! A nonzero adjugate of a singular numerical 3×3 matrix gives
its exact kernel line. The proof uses a literal two-by-two minor. -/
open scoped Matrix BigOperators
namespace M3Integration
open Module
variable {K:Type*} [Field K]

theorem adjugate_nonzero_rank_ge_two (M:Matrix (Fin 3) (Fin 3) K) (h:M.adjugate≠0) : 2≤M.rank := by
  classical
  have hn:¬∀ p q i j:Fin 3,M p i*M q j=M p j*M q i := by
    intro hm
    exact h (adjugate_all_minors_zero M hm)
  push_neg at hn
  obtain ⟨p,q,i,j,hij⟩:=hn
  let L:=M.submatrix (![p,q]:Fin 2→Fin 3) (![i,j]:Fin 2→Fin 3)
  have hL:L.det≠0 := by
    rw [Matrix.det_fin_two]
    change M p i*M q j-M p j*M q i≠0
    exact sub_ne_zero.mpr hij
  have hr:=Matrix.rank_of_det_ne_zero hL
  rw [Fintype.card_fin] at hr
  have he:=Matrix.rank_submatrix_le_of_finite_width M (![p,q]:Fin 2→Fin 3) (![i,j]:Fin 2→Fin 3)
  change L.rank≤M.rank at he
  omega

theorem adjugate_factor_kernel (M:Matrix (Fin 3) (Fin 3) K) (h:M.det=0)
    (u v:Fin 3→K) (hu:u≠0) (hv:v≠0) (c:K) (hc:c≠0)
    (hf:M.adjugate=c • Matrix.vecMulVec u v) : M.mulVecLin.ker=K∙u := by
  classical
  have hA:M.adjugate≠0 := by
    intro hz
    obtain ⟨i,hi⟩:∃ i,u i≠0:=by by_contra! h;exact hu (funext h)
    obtain ⟨j,hj⟩:∃ j,v j≠0:=by by_contra! h;exact hv (funext h)
    have he:=congrFun (congrFun (hf.symm.trans hz) i) j
    simp only [Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul,Matrix.zero_apply] at he
    exact mul_ne_zero hc (mul_ne_zero hi hj) he
  have hrank:=adjugate_nonzero_rank_ge_two M hA
  have huKer:u∈M.mulVecLin.ker := by
    obtain ⟨j,hj⟩:∃ j,v j≠0:=by by_contra! h;exact hv (funext h)
    have he:M*M.adjugate=0 := by rw [Matrix.mul_adjugate,h,zero_smul]
    rw [hf,Matrix.mul_smul,Matrix.mul_vecMulVec] at he
    apply LinearMap.mem_ker.mpr
    funext p
    have hh:=congrFun (congrFun he p) j
    simp only [Matrix.smul_apply,Matrix.vecMulVec_apply,Matrix.zero_apply,smul_eq_mul] at hh
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hc)).resolve_right hj
  have hspan:K∙u≤M.mulVecLin.ker:=(Submodule.span_singleton_le_iff_mem _ _).mpr huKer
  have hd:=M.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin] at hd
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  symm
  apply Submodule.eq_of_le_of_finrank_le hspan
  rw [finrank_span_singleton hu]
  omega

set_option pp.fullNames true
#print axioms adjugate_nonzero_rank_ge_two
#print axioms adjugate_factor_kernel
end M3Integration
