module

public import BinaryMatroid.Formulations
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
noncomputable section
namespace BinaryMatroid
open Module Submodule Set

variable {F E : Type} [Field F] [Algebra Bit F] {m d h p : ℕ}

namespace Defect
variable (A : Defect F m d) (θ : Basis (Fin h) Bit F)

/-- Original labels in the padded matrix. -/
def groups (h p : ℕ) (I : Set (Fin m × F)) : Set (Padded F m h p) :=
  Sum.inl '' ((univ : Set (Fin h)) ×ˢ I)

theorem physical_rank (S : Set (Padded F m h p)) :
    ((A.matrix θ p).submatrix id (fun i : S => i.val)).rank = rankOn (A.rep θ p) S := by
  rw [rankOn,image_eq_range]
  rfl

theorem complete_groups (p : ℕ) (I : Set (Fin m × F)) :
    rankOn (A.rep θ p) (groups h p I) =
      h * finrank F (span F ((fun j : Fin m × F => A.col j.1 j.2) '' I)) := by
  let v : I → A.Space := fun j => A.col j.val.1 j.val.2
  let w := groupCols θ (A.coords ∘ v)
  have he : A.rep θ p '' groups h p I = Set.range ((binCoords θ).toLinearMap ∘ w) := by
    ext x
    constructor
    · rintro ⟨_,⟨⟨l,j⟩,⟨_,hj⟩,rfl⟩,rfl⟩
      exact ⟨(l,⟨j,hj⟩),rfl⟩
    · rintro ⟨⟨l,j⟩,rfl⟩
      exact ⟨_,⟨(l,j.val),⟨mem_univ _,j.property⟩,rfl⟩,rfl⟩
  rw [rankOn,he,Set.range_comp,← Submodule.map_span,map_dim _ (binCoords θ).injective,
    image_eq_range]
  change rk Bit (groupCols θ (A.coords ∘ v)) = h * rk F v
  rw [group_rank]
  change h * rk F (A.coords.toLinearMap ∘ v) = _
  rw [rk,Set.range_comp,← Submodule.map_span,map_dim _ A.coords.injective]
  rfl

theorem no_loops_selected {S : Set (Padded F m h p)} (hs : Indep (A.rep θ p) S)
    (j : Fin p) : Sum.inr j ∉ S :=
  fun hj => LinearIndepOn.ne_zero hs hj (A.loops_zero θ j)

/-- Every active column survives padding with the same vector and label. -/
theorem pad_columns (p : ℕ) (j : Fin h × (Fin m × F)) :
    A.rep θ p (Sum.inl j) = A.rep θ 0 (Sum.inl j) := rfl

end Defect

variable [Finite E]

open scoped Classical in
def cost (X : Set E) (c T : ℕ) (i : E) : ℕ := if i ∈ X then c else c+T

theorem cost_sum (X S : Set E) (c T : ℕ) (β : ℝ) :
    (Objective.min β c T).value X S =
      -∑ i ∈ S.toFinite.toFinset, (cost X c T i : ℝ) := by
  classical
  have he (i : E) : (cost X c T i : ℝ) =
      (c:ℝ) + (T:ℝ)*(if i ∉ X then 1 else 0) := by
    by_cases h : i ∈ X <;> simp [cost,h]
  have hs : (S.toFinite.toFinset.filter fun i => i ∉ X).card = (S \ X).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext
    simp
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_boole,hs,← Set.ncard_eq_toFinset_card, mul_comm _ (c:ℝ)]
  rfl

end BinaryMatroid
