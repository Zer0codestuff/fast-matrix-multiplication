import CoefficientGaugeRank
import TraceAnnihilator
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! Two-dimensional binary coefficient spaces containing an invertible
member, and hyperplanes with full-rank trace normal, are equivalent
to symmetric matrix spaces in every characteristic. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module
variable {K:Type*} [Field K]

theorem binary_single_symmetric_form (T:BinMat K) :
    ∃ G:BinMat K,G.det≠0∧G.transpose=G∧(G*T).transpose=G*T := by
  by_cases hb:T 0 1≠0
  · let G:BinMat K:=!![(T 0 0-T 1 1)/T 0 1,1;1,0]
    have hG:G.transpose=G:=by ext i j;fin_cases i <;> fin_cases j <;> rfl
    refine ⟨G,by simp [G,Matrix.det_fin_two],hG,?_⟩
    rw [Matrix.transpose_mul,hG]
    exact (upper_offdiag_common_form T T rfl hb).symm
  · by_cases hc:T 1 0≠0
    · let G:BinMat K:=!![0,1;1,(T 1 1-T 0 0)/T 1 0]
      have hG:G.transpose=G:=by ext i j;fin_cases i <;> fin_cases j <;> rfl
      refine ⟨G,by simp [G,Matrix.det_fin_two],hG,?_⟩
      rw [Matrix.transpose_mul,hG]
      exact (lower_offdiag_common_form T T rfl hc).symm
    · push_neg at hb hc
      refine ⟨1,by simp,by simp,?_⟩
      rw [Matrix.one_mul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb,hc]

theorem binary_small_space_with_one_symmetric
    (L:Submodule K (BinMat K)) (hL:Module.finrank K L≤2) (h1:(1:BinMat K)∈L) :
    ∃ G:BinMat K,G.det≠0∧∀ A∈L,(G*A).transpose=G*A := by
  classical
  by_cases he:L≤K∙(1:BinMat K)
  · refine ⟨1,by simp,fun A hA=>?_⟩
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (he hA)
    rw [←hc,Matrix.one_mul,Matrix.transpose_smul,Matrix.transpose_one]
  · have hh:∃ T∈L,T∉K∙(1:BinMat K):=by
      by_contra! hbad
      exact he hbad
    obtain ⟨T,hT,hT0⟩:=hh
    let B:=K∙(1:BinMat K)⊔K∙T
    have hB:Module.finrank K B=2:=by
      change Module.finrank K (K∙(1:BinMat K)⊔K∙T:Submodule K (BinMat K))=2
      rw [Submodule.finrank_sup_span_singleton hT0,finrank_span_singleton one_ne_zero]
    have hB0:B≤L:=sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr h1)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hT)
    have hEq:B=L:=Submodule.eq_of_le_of_finrank_le hB0 (by omega)
    obtain ⟨G,hG,hGs,hGT⟩:=binary_single_symmetric_form T
    refine ⟨G,hG,fun A hA=>?_⟩
    rw [←hEq] at hA
    obtain ⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hA
    obtain ⟨x,rfl⟩:=Submodule.mem_span_singleton.mp ha
    obtain ⟨y,rfl⟩:=Submodule.mem_span_singleton.mp hb
    rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul,hGs,hGT]

def binaryLeftMul (T:BinMat K) : BinMat K→ₗ[K]BinMat K where
  toFun A:=T*A
  map_add' A B:=Matrix.mul_add T A B
  map_smul' c A:=Matrix.mul_smul _ _ _

theorem binary_small_space_unit_symmetric
    (L:Submodule K (BinMat K)) (hL:Module.finrank K L≤2)
    (T:BinMat K) (hT:T∈L) (hdet:T.det≠0) :
    ∃ G:BinMat K,G.det≠0∧∀ A∈L,(G*A).transpose=G*A := by
  let L':=L.map (binaryLeftMul T⁻¹)
  have hL':Module.finrank K L'≤2:=(Submodule.finrank_map_le _ _).trans hL
  have h1:(1:BinMat K)∈L':=⟨T,hT,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)⟩
  obtain ⟨G,hG,hform⟩:=binary_small_space_with_one_symmetric L' hL' h1
  have hTI:T⁻¹.det≠0:=(Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hdet)).ne_zero
  refine ⟨G*T⁻¹,by rw [Matrix.det_mul];exact mul_ne_zero hG hTI,fun A hA=>?_⟩
  rw [Matrix.mul_assoc]
  exact hform _ ⟨A,hA,rfl⟩

/-- A rank-two trace normal turns a coefficient hyperplane into a
symmetric one by a single left gauge, including in characteristic two. -/
theorem binary_trace_normal_unit_symmetric
    (L:Submodule K (BinMat K)) (N:BinMat K) (hN:N∈traceAnnihilator L) (hdet:N.det≠0) :
    ∃ G:BinMat K,G.det≠0∧∀ A∈L,(G*A).transpose=G*A := by
  let J:BinMat K:=!![0,(-1:K);1,0]
  have hJ:J.det≠0:=by simp [J,Matrix.det_fin_two]
  let G:=J*N
  refine ⟨G,by rw [Matrix.det_mul];exact mul_ne_zero hJ hdet,fun A hA=>?_⟩
  have htrace:= (mem_traceAnnihilator_iff L N).mp hN A hA
  change (∑ i:Fin 2,∑ j:Fin 2,A i j*N j i)=0 at htrace
  have he:(N*A) 0 0+(N*A) 1 1=0:=by
    simp [Matrix.mul_apply,Fin.sum_univ_two] at htrace ⊢
    linear_combination htrace
  change (J*N*A).transpose=J*N*A
  rw [Matrix.mul_assoc]
  let M:=N*A
  have hm0 (j:Fin 2):(J*M) 0 j= -M 1 j:=by
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    change 0*M 0 j+(-1)*M 1 j= -M 1 j
    ring
  have hm1 (j:Fin 2):(J*M) 1 j=M 0 j:=by
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    change 1*M 0 j+0*M 1 j=M 0 j
    ring
  change M 0 0+M 1 1=0 at he
  change (J*M).transpose=J*M
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · change (J*M) 1 0=(J*M) 0 1
    rw [hm1,hm0]
    linear_combination he
  · change (J*M) 0 1=(J*M) 1 0
    rw [hm0,hm1]
    linear_combination -he
  · rfl

#print axioms binary_single_symmetric_form
#print axioms binary_small_space_unit_symmetric
#print axioms binary_trace_normal_unit_symmetric
end M3Foundation
