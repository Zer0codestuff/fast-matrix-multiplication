import AnnularRescaling

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Uniform radial distance linearization around a point approaching the
    unit sphere. The bound is exact and does not divide by its norm. -/
theorem annular_norm_linearization (x e z : V) (h B : ℝ)
    (hh : 0<h) (hB : 0≤B) (he : ‖e‖=1) (hz : ‖z‖≤B) :
    |(‖h • z+x‖-‖x‖)/h-⟪e,z⟫_ℝ|≤2*B*‖x-e‖+h*B^2 := by
  let q := (‖h • z+x‖-‖x‖)/h
  have hq : |q|≤B := by
    dsimp [q]
    rw [abs_div,abs_of_pos hh]
    apply (div_le_iff₀ hh).mpr
    have hh' := abs_norm_sub_norm_le (h • z+x) x
    rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos hh] at hh'
    exact hh'.trans (by nlinarith)
  have heq : ‖h • z+x‖=‖x‖+h*q := by dsimp [q]; field_simp [hh.ne']; ring
  have hsq := norm_add_sq_real (h • z) x
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh,real_inner_smul_left,←real_inner_comm z x,heq] at hsq
  have hqeq : (‖x‖)*q-⟪x,z⟫_ℝ=h*(‖z‖^2-q^2)/2 := by
    nlinarith [mul_left_cancel₀ hh.ne' (show h*(2*‖x‖*q+h*q^2)=h*(h*‖z‖^2+2*⟪x,z⟫_ℝ) by nlinarith)]
  have hnorm : |1-‖x‖|≤‖x-e‖ := by
    rw [abs_sub_comm,←he]
    exact abs_norm_sub_norm_le x e
  have hinner : |⟪x-e,z⟫_ℝ|≤‖x-e‖*B :=
    (abs_real_inner_le_norm (x-e) z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  have hq2 : q^2≤B^2 := by
    have h := (sq_le_sq₀ (abs_nonneg _) hB).mpr hq
    simpa only [sq_abs] using h
  have hz2 : ‖z‖^2≤B^2 := (sq_le_sq₀ (norm_nonneg _) hB).mpr hz
  have hsqdiff : |‖z‖^2-q^2|≤2*B^2 := (abs_sub _ _).trans (by
    rw [abs_of_nonneg (sq_nonneg ‖z‖),abs_of_nonneg (sq_nonneg q)]
    linarith)
  have h1 : |(1-‖x‖)*q|≤‖x-e‖*B := by
    rw [abs_mul]
    exact mul_le_mul hnorm hq (abs_nonneg _) (norm_nonneg _)
  have h2 : |h*(‖z‖^2-q^2)/2|≤h*B^2 := by
    rw [abs_div,abs_mul,abs_of_pos hh,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [mul_le_mul_of_nonneg_left hsqdiff hh.le]
  have hdecomp : q-⟪e,z⟫_ℝ=(1-‖x‖)*q+⟪x-e,z⟫_ℝ+h*(‖z‖^2-q^2)/2 := by
    rw [inner_sub_left,←hqeq]
    ring
  change |q-⟪e,z⟫_ℝ|≤_
  rw [hdecomp]
  calc
    _ ≤ |(1-‖x‖)*q+⟪x-e,z⟫_ℝ| +|h*(‖z‖^2-q^2)/2| := abs_add_le _ _
    _ ≤ (|(1-‖x‖)*q| +|⟪x-e,z⟫_ℝ|)+|h*(‖z‖^2-q^2)/2| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (‖x-e‖*B+‖x-e‖*B)+h*B^2 := add_le_add (add_le_add h1 hinner) h2
    _ = _ := by ring

end Brezis
