import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-! If part of an identity decomposition vanishes on a subspace and the
sum of the remaining ranks exhausts its dimension, each remaining range
is contained in that subspace. -/
open scoped BigOperators
namespace M3Foundation
variable {K X I : Type*} [Field K] [AddCommGroup X] [Module K X]
variable [FiniteDimensional K X] [Fintype I]

theorem identity_residual_ranges [DecidableEq I] (f : I → X →ₗ[K] X)
    (hs : ∑ i, f i = LinearMap.id)
    (G : Finset I) (H : Submodule K X)
    (hkill : ∀ i∈G, H ≤ (f i).ker)
    (hbudget : (∑ i, if i∈G then 0 else Module.finrank K (f i).range) ≤
      Module.finrank K H) :
    ∀ i∉G, (f i).range ≤ H := by
  classical
  let W : I → Submodule K X := fun i => if i∈G then ⊥ else (f i).range
  let F : (∀ i, W i) →ₗ[K] X := {
    toFun v := ∑ i, (v i : X)
    map_add' v w := by
      change (∑ i, ((v i : X)+(w i : X))) = _
      rw [Finset.sum_add_distrib]
    map_smul' a v := by
      change (∑ i, a • (v i : X)) = _
      rw [← Finset.smul_sum]
      rfl }
  have hW (i : I) : Module.finrank K (W i) =
      if i∈G then 0 else Module.finrank K (f i).range := by
    by_cases hi : i∈G
    · have he : W i = ⊥ := if_pos hi
      rw [he,if_pos hi,finrank_bot]
    · have he : W i = (f i).range := if_neg hi
      rw [he,if_neg hi]
  have hdom : Module.finrank K (∀ i, W i) ≤ Module.finrank K H := by
    rw [Module.finrank_pi_fintype]
    simpa only [hW] using hbudget
  have hdim := LinearMap.finrank_range_add_finrank_ker F
  have hrange : Module.finrank K F.range ≤ Module.finrank K H := by omega
  have hsub : H ≤ F.range := by
    intro x hx
    have hmem (i : I) : f i x ∈ W i := by
      by_cases hi : i∈G
      · simp only [W,hi,ite_true,Submodule.mem_bot]
        exact hkill i hi hx
      · simp only [W,hi,ite_false]
        exact ⟨x,rfl⟩
    refine ⟨fun i => ⟨f i x,hmem i⟩,?_⟩
    change (∑ i, f i x) = x
    simpa only [LinearMap.sum_apply,LinearMap.id_apply] using congrArg
      (fun z : X →ₗ[K] X => z x) hs
  have heq : H = F.range := Submodule.eq_of_le_of_finrank_le hsub hrange
  intro i hi z hz
  have hw : z ∈ W i := by simpa [W,hi] using hz
  rw [heq]
  let v : ∀ j, W j := Pi.single i ⟨z,hw⟩
  refine ⟨v,?_⟩
  change (∑ j, (v j : X)) = z
  rw [Finset.sum_eq_single i]
  · simp [v]
  · intro j hj hji
    simp [v,Pi.single_apply,hji]
  · simp

#print axioms identity_residual_ranges
end M3Foundation
