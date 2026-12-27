import Kreiss.Constants
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace Kreiss
open Finset

abbrev Exterior := {z : ℂ // 1 < ‖z‖}

instance : Nonempty Exterior := ⟨⟨2, by norm_num⟩⟩

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

def weighted (A : B) (z : Exterior) : ℝ := (‖z.val‖ - 1) * ‖resolvent A z.val‖
def K (A : B) : ℝ := ⨆ z : Exterior, weighted A z

structure FiniteK (A : B) : Prop where
  regular : ∀ z : Exterior, z.val ∈ resolventSet ℂ A
  bounded : BddAbove (Set.range (weighted A))

theorem FiniteK.le {A : B} (h : FiniteK A) (z : Exterior) : weighted A z ≤ K A :=
  le_ciSup h.bounded z

theorem K_nonneg {A : B} (h : FiniteK A) : 0 ≤ K A :=
  let z := Classical.arbitrary Exterior
  le_trans (mul_nonneg (sub_nonneg.mpr z.property.le) (norm_nonneg _)) (h.le z)

theorem nilpotent_resolvent {A : B} {n : ℕ} (hA : A^n = 0) {z : ℂ} (hz : z ≠ 0) :
    z ∈ resolventSet ℂ A ∧
    resolvent A z = z⁻¹ • ∑ j ∈ range n, (z⁻¹ • A)^j := by
  let s := ∑ j ∈ range n, (z⁻¹ • A)^j
  have he : algebraMap ℂ B z - A = z • (1 - z⁻¹ • A) := by
    rw [smul_sub, smul_inv_smul₀ hz, Algebra.algebraMap_eq_smul_one]
  have hl : (algebraMap ℂ B z - A) * (z⁻¹ • s) = 1 := by
    rw [he, smul_mul_assoc, mul_smul_comm, smul_inv_smul₀ hz]
    unfold s
    rw [mul_neg_geom_sum, smul_pow, hA, smul_zero, sub_zero]
  have hr : (z⁻¹ • s) * (algebraMap ℂ B z - A) = 1 := by
    rw [he, smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ hz]
    unfold s
    rw [geom_sum_mul_neg, smul_pow, hA, smul_zero, sub_zero]
  have hu : z ∈ resolventSet ℂ A := isUnit_iff_exists.mpr ⟨_, hl, hr⟩
  exact ⟨hu, (spectrum.resolvent_eq_iff_mul_left_eq_one hu).mpr hl⟩

def nilBound (A : B) (n : ℕ) := ∑ j ∈ range n, 1 / Cstar (j+1) * ‖A^j‖

theorem nilpotent_bound {A : B} {n : ℕ} (hA : A^n = 0) :
    FiniteK A ∧ K A ≤ nilBound A n := by
  have hz (z : Exterior) : z.val ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one z.property)
  have hb (z : Exterior) : weighted A z ≤ nilBound A n := by
    unfold weighted nilBound
    rw [(nilpotent_resolvent hA (hz z)).2, Finset.smul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sub_nonneg.mpr z.property.le)) ?_
    rw [Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [smul_pow, norm_smul, norm_smul, norm_pow, norm_inv, ← mul_assoc ‖z.val‖⁻¹, ← pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (radius_bound j z.property) (norm_nonneg _)
  exact ⟨⟨fun z => (nilpotent_resolvent hA (hz z)).1,
    ⟨_, Set.forall_mem_range.mpr hb⟩⟩, ciSup_le hb⟩
end Kreiss
