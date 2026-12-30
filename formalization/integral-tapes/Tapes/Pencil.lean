module
public import Tapes.Cycle

/-! Singular directions and row restriction on a two-dimensional wire. -/
@[expose] public section
noncomputable section
namespace Tapes.Cycle
open Matrix Finset
open scoped Classical
variable {K V T : Type} [Field K] [AddCommGroup V] [Module K V]
variable {A B C D : Site K V T}

theorem bit_cases (i : Bit) : i = 0 ∨ i = 1 := by fin_cases i <;> decide

theorem splitSq (M : Sq K) (h : M.det = 0) : ∃ p q, M = vecMulVec p q := by
  by_cases hm : M = 0
  · exact ⟨0,0,by simp [hm]⟩
  obtain ⟨i,j,hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra! hzero
    exact hm (Matrix.ext fun i j => hzero i j)
  refine ⟨fun k => M k j, fun l => M i l / M i j, ?_⟩
  ext k l
  rw [vecMulVec_apply, ← mul_div_assoc, eq_div_iff hij]
  rw [det_fin_two] at h
  rcases bit_cases i with rfl|rfl <;> rcases bit_cases j with rfl|rfl <;>
    rcases bit_cases k with rfl|rfl <;> rcases bit_cases l with rfl|rfl <;>
    first | ring1 | linear_combination h | linear_combination -h

open Polynomial in
theorem singularDir [IsAlgClosed K] (M N : Sq K) :
    ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ (x • M + y • N).det = 0 := by
  by_cases h : M.det = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simpa⟩
  let c := M 0 0 * N 1 1 + N 0 0 * M 1 1 - M 0 1 * N 1 0 - N 0 1 * M 1 0
  let P := C M.det * X^2 + C c * X + C N.det
  have hd : P.degree ≠ 0 := by
    intro he
    have hz : P.coeff 2 = 0 := coeff_eq_zero_of_degree_lt (by rw [he]; norm_num)
    exact h (by simpa [P, coeff_C_mul, coeff_X_pow] using hz)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root P hd
  refine ⟨z,1,Or.inr one_ne_zero,?_⟩
  simp only [IsRoot.def, P, eval_add, eval_mul, eval_C, eval_pow, eval_X, det_fin_two, c] at hz
  simp only [det_fin_two, one_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination hz

theorem pencil [IsAlgClosed K] (M : Bit → Sq K) :
    ∃ f g : Row K, ∃ p q : Row K,
      (∃ i, f i ≠ 0) ∧ (∃ i, g i ≠ 0) ∧ g ⬝ᵥ f = 0 ∧
        ∑ i, f i • M i = vecMulVec p q := by
  obtain ⟨x,y,h,hd⟩ := singularDir (M 0) (M 1)
  obtain ⟨p,q,hpq⟩ := splitSq _ hd
  refine ⟨![x,y],![y,-x],p,q,?_,?_,?_,?_⟩
  · exact h.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
  · exact h.elim (fun h => ⟨1,neg_ne_zero.mpr h⟩) (fun h => ⟨0,h⟩)
  · simp [dotProduct,Fin.sum_univ_two,mul_comm]
  · simpa [Fin.sum_univ_two] using hpq

theorem sameRange {X Y : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K X] {f g : X →ₗ[K] Y}
    (hi : LinearMap.range f ≤ LinearMap.range g)
    (hk : LinearMap.ker f ≤ LinearMap.ker g) :
    LinearMap.range f = LinearMap.range g := by
  apply Submodule.eq_of_le_of_finrank_le hi
  have := Submodule.finrank_mono hk
  have := f.finrank_range_add_finrank_ker
  have := g.finrank_range_add_finrank_ker
  omega

end Tapes.Cycle
