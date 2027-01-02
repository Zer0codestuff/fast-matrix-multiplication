import BrezisPrelude
import Mathlib.Analysis.BoxIntegral.Partition.SubboxInduction
import Mathlib.Analysis.BoxIntegral.Partition.Measure

open MeasureTheory Set Finset Function
open scoped BigOperators
namespace Brezis.Dyadic

variable {ι : Type*} [Fintype ι]
open BoxIntegral

noncomputable def mass (I : Box ι) : ℝ := (volume : Measure (ι → ℝ)).real I

theorem mass_pos (I : Box ι) : 0 < mass I := by
  unfold mass
  rw [Measure.real_def, Box.volume_apply']
  exact Finset.prod_pos (fun i _ => sub_pos.mpr (I.lower_lt_upper i))

/-- Actual center subdivisions of Mathlib's half-open Euclidean coordinate boxes. -/
theorem split_mass (I : Box ι) (s : Set ι) :
    mass (I.splitCenterBox s) = mass I / (2:ℝ)^(Fintype.card ι) := by
  simp only [mass, Measure.real_def, Box.volume_apply']
  simp only [Box.upper_sub_lower_splitCenterBox, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]

/-- Exact integral additivity for the disjoint center subboxes. -/
theorem integral_split (I : Box ι) (f : (ι → ℝ) → ℝ)
    (hf : IntegrableOn f I volume) :
    (∫ x in I, f x) = ∑ s : Set ι, ∫ x in I.splitCenterBox s, f x := by
  classical
  nth_rw 1 [← I.iUnion_coe_splitCenterBox]
  apply integral_iUnion_fintype
  · intro s; exact (I.splitCenterBox s).measurableSet_coe
  · intro s t hst; exact I.disjoint_splitCenterBox hst
  · intro s; exact hf.mono_set (I.splitCenterBox_le s)

/-- If a parent cell has small average absolute value, any child has at most
    2^N times that average, from the exact volume ratio. -/
theorem child_average_bound {E : Type*} [NormedAddCommGroup E]
    (I : Box ι) (s : Set ι) (b : (ι → ℝ) → E) (ell : ℝ)
    (hb : IntegrableOn (fun x => ‖b x‖) I volume)
    (hpar : (∫ x in I, ‖b x‖) ≤ ell*mass I) :
    (∫ x in I.splitCenterBox s, ‖b x‖) ≤
      (2:ℝ)^(Fintype.card ι)*ell*mass (I.splitCenterBox s) := by
  have hm : (∫ x in I.splitCenterBox s, ‖b x‖) ≤ ∫ x in I, ‖b x‖ :=
    setIntegral_mono_set hb (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
      (Filter.Eventually.of_forall (I.splitCenterBox_le s))
  calc
    _ ≤ ell*mass I := hm.trans hpar
    _ = _ := by
      rw [split_mass]
      have hn : (2:ℝ)^(Fintype.card ι) ≠ 0 := by positivity
      field_simp [hn]

/-- The finite-depth dyadic stopping argument in the exact geometric box tree.
    P is the small-average condition, E the tail integral, B the original energy.
    Any stopped child has the proved relative estimate; sufficiently small good
    boxes have the estimate (indeed their tail is empty for continuous fields).
    This avoids any infinite partition construction. -/
theorem finite_dyadic_stopping (I : Box ι) (D : ℕ) (P : Box ι → Prop)
    (E B : Box ι → ℝ) (C : ℝ)
    (hE : ∀ J ≤ I, E J = ∑ s : Set ι, E (J.splitCenterBox s))
    (hB : ∀ J ≤ I, B J = ∑ s : Set ι, B (J.splitCenterBox s))
    (hstop : ∀ J ≤ I, P J → ∀ s, ¬ P (J.splitCenterBox s) →
       E (J.splitCenterBox s) ≤ C*B (J.splitCenterBox s))
    (hleaf : ∀ J ≤ I, (∀ i, J.upper i - J.lower i ≤ (I.upper i - I.lower i)/2^D) →
       P J → E J ≤ C*B J) (hroot : P I) : E I ≤ C*B I := by
  have h : ∀ (k : ℕ) (J : Box ι), J ≤ I →
      (∀ i, (J.upper i-J.lower i)/(2:ℝ)^k ≤ (I.upper i-I.lower i)/2^D) →
      P J → E J ≤ C*B J := by
    intro k
    induction k with
    | zero =>
        intro J hJI hw hP
        exact hleaf J hJI (by simpa using hw) hP
    | succ k ih =>
        intro J hJI hw hP
        rw [hE J hJI, hB J hJI, mul_sum]
        apply sum_le_sum
        intro s hs
        by_cases hp : P (J.splitCenterBox s)
        · apply ih (J.splitCenterBox s) ((J.splitCenterBox_le s).trans hJI) _ hp
          intro i
          rw [Box.upper_sub_lower_splitCenterBox, div_div]
          simpa [pow_succ, mul_comm] using hw i
        · exact hstop J hJI hP s hp
  exact h D I le_rfl (fun _ => le_rfl) hroot

end Brezis.Dyadic
