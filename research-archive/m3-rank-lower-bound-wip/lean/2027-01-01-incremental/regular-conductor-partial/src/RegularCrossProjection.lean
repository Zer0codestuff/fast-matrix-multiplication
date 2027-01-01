import RegularFiniteRankOpen4
import Mathlib.LinearAlgebra.CrossProduct
/-! Literal cross-product projection represents Q/Kη in every
characteristic. Four dyad independence is invariant under the chosen
linear quotient frame at a nonzero η. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native
variable {K:Type*} [Field K]

theorem cross_kernel_line (eta:Fin 3→K) (heta:eta≠0) : (crossProduct eta).ker=K∙eta := by
  apply le_antisymm
  · intro v hv
    by_contra hn
    have hi:LinearIndependent K ![eta,v]:=by
      rw [LinearIndependent.pair_iff' heta]
      intro t ht
      exact hn (Submodule.mem_span_singleton.mpr ⟨t,ht⟩)
    exact ((crossProduct_ne_zero_iff_linearIndependent).mpr hi) hv
  · rintro v hv
    obtain ⟨t,rfl⟩:=Submodule.mem_span_singleton.mp hv
    apply LinearMap.mem_ker.mpr
    rw [map_smul,cross_self,smul_zero]

noncomputable def crossDyadMap (l v:Fin 3→K) : (Fin 3→K)→ₗ[K]Matrix (Fin 3) (Fin 3) K where
  toFun eta:=Matrix.vecMulVec l (eta ⨯₃ v)
  map_add' eta x:=by
    ext i j
    simp [LinearMap.map_add₂,Matrix.vecMulVec_apply,Pi.add_apply,mul_add]
  map_smul' t eta:=by
    ext i j
    simp [LinearMap.map_smul₂,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc]

theorem cross_sum_special (v w:Fin 3→K) : (v+w) ⨯₃ v= -(v ⨯₃ w)∧(v+w) ⨯₃ w=v ⨯₃ w:=by
  constructor <;> simp [LinearMap.map_add₂,cross_self]

theorem cross_proj_outside_plane (v w x:Fin 3→K) (hv:v≠0) (hw:w∉K∙v)
    (hx:x∉(K∙v)⊔(K∙w)) : (v+w) ⨯₃ x∉K∙((v+w) ⨯₃ v) := by
  have heta:v+w≠0:=by
    intro hz
    have hneg:w= -v:=eq_neg_of_add_eq_zero_left (by rw [add_comm];exact hz)
    exact hw (Submodule.mem_span_singleton.mpr ⟨-1,by simpa using hneg.symm⟩)
  intro hi
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hi
  have he:x-t•v∈(crossProduct (v+w)).ker:=by
    apply LinearMap.mem_ker.mpr
    rw [map_sub,map_smul,ht,sub_self]
  rw [cross_kernel_line (v+w) heta] at he
  obtain ⟨s,hs⟩:=Submodule.mem_span_singleton.mp he
  apply hx
  let H:=(K∙v)⊔(K∙w)
  have hvH:v∈H:=(show K∙v≤H from le_sup_left) (Submodule.mem_span_singleton_self v)
  have hwH:w∈H:=(show K∙w≤H from le_sup_right) (Submodule.mem_span_singleton_self w)
  have hsum:s•(v+w)+t•v∈H:=H.add_mem (H.smul_mem s (H.add_mem hvH hwH)) (H.smul_mem t hvH)
  rw [hs,sub_add_cancel] at hsum
  exact hsum

#print axioms cross_kernel_line
#print axioms cross_proj_outside_plane
end M3Atoms
