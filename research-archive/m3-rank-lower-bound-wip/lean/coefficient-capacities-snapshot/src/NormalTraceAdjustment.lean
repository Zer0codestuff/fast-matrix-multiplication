import NormalSingletonGuard
/-! Native fixed-row evaluation on a codimension-one test space. The
trace constraint is removable precisely when a kernel direction of the
row is not killed by the normal. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Native M3Conductor M3Pointcap
variable {K Q S : Type*} [Field K] [Fintype Q] [Fintype S]

theorem normalTests_singleton_iff (N : Matrix Q S K) (B : Matrix S Q K) :
    B∈normalTests (K∙N)↔traceLinearMap B N=0 := by
  constructor
  · intro h
    exact (mem_normalTests (K∙N) B).mp h _ (Submodule.subset_span (by simp))
  · intro h
    apply (mem_normalTests (K∙N) B).mpr
    intro V hV
    obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hV
    rw [map_smul,h,smul_zero]

theorem traceNormal_outer_eval (N : Matrix Q S K) (x:S→K) (r:Q→K) :
    traceLinearMap (Matrix.vecMulVec x r) N=dotProduct r (N.mulVec x) := by
  have he : traceLinearMap (Matrix.vecMulVec x r) N=traceLinearMap N (Matrix.vecMulVec x r) := by
    change Matrix.trace (Matrix.vecMulVec x r*N)=Matrix.trace (N*Matrix.vecMulVec x r)
    exact Matrix.trace_mul_comm _ _
  rw [he,trace_outer_normal]

theorem normalTests_row_surjective (N : Matrix Q S K) (b : S→K) (hb:b≠0)
    (x:S→K) (hx:dotProduct b x=0) (hNx:N.mulVec x≠0) (r:Q→K) :
    ∃ B∈normalTests (K∙N),Matrix.vecMul b B=r := by
  classical
  obtain ⟨s,hs⟩:=exists_nonzero_coord hb
  obtain ⟨q,hq⟩:=exists_nonzero_coord hNx
  let x₀:S→K:=Pi.single s (b s)⁻¹
  let y:Q→K:=Pi.single q (N.mulVec x q)⁻¹
  have hx₀ : dotProduct b x₀=1 := by rw [dotProduct_single,mul_inv_cancel₀ hs]
  have hy : dotProduct y (N.mulVec x)=1 := by rw [single_dotProduct,inv_mul_cancel₀ hq]
  let A:=Matrix.vecMulVec x₀ r
  let D:=Matrix.vecMulVec x y
  let c:=traceLinearMap A N
  refine ⟨A-c • D,?_,?_⟩
  · apply (normalTests_singleton_iff N _).mpr
    have hl := tracePairLin (A-c • D) N
    change tracePairLin (A-c • D) N=0
    change (∑ s,∑ q,(A s q-(c • D) s q)*N q s)=0
    have he : traceLinearMap D N=1 := by rw [traceNormal_outer_eval,hy]
    simp only [Matrix.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib]
    simp_rw [mul_assoc,← Finset.mul_sum]
    change c-c*traceLinearMap D N=0
    rw [he,mul_one,sub_self]
  · change Matrix.vecMul b (A-c • D)=r
    rw [Matrix.vecMul_sub,Matrix.vecMul_smul,Matrix.vecMul_vecMulVec,Matrix.vecMul_vecMulVec,hx₀,hx,one_smul,zero_smul,smul_zero,sub_zero]

theorem normal_row_factor_from_kernel (N : Matrix Q S K) (b:S→K) (hb:b≠0)
    (h : ∀ x:S→K,dotProduct b x=0→N.mulVec x=0) :
    ∃ u:Q→K,N=Matrix.vecMulVec u b := by
  classical
  obtain ⟨s,hs⟩:=exists_nonzero_coord hb
  let x₀:S→K:=Pi.single s (b s)⁻¹
  have hx₀ : dotProduct b x₀=1 := by rw [dotProduct_single,mul_inv_cancel₀ hs]
  refine ⟨N.mulVec x₀,?_⟩
  ext q t
  have he : dotProduct b (Pi.single t (1:K)-b t • x₀)=0 := by
    rw [dotProduct_sub,dotProduct_single,dotProduct_smul,hx₀,smul_eq_mul,mul_one,sub_self]
  have hh:=h _ he
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_single_one] at hh
  have hz:=congrFun hh q
  change N q t-b t*N.mulVec x₀ q=0 at hz
  change N q t=N.mulVec x₀ q*b t
  simpa [mul_comm] using sub_eq_zero.mp hz

#print axioms normalTests_row_surjective
#print axioms normal_row_factor_from_kernel
end M3Foundation
