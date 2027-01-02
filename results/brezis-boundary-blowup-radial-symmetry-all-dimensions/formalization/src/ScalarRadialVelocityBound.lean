import ScalarMonotoneIterations
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

theorem scalar_radial_flux_jet (v R : ℝ→ℝ) (m : ℕ) (t : ℝ) (ht : 0<t)
    (hv : HasDerivAt v (R t-(m:ℝ)/t*v t) t) :
    HasDerivAt (fun x=>x^m*v x) (t^m*R t) t := by
  have hh := ((hasDerivAt_id t).fun_pow m).mul hv
  convert hh using 1
  · funext x; rfl
  · cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.cast_succ,Nat.add_sub_cancel,pow_succ,id_eq,mul_one]
      field_simp [ht.ne'] <;> ring

/-- Literal mean-value bound between arbitrary two points of a compact
    interval, when the actual derivative is uniformly bounded there. -/
theorem scalar_deriv_abs_bound (y d : ℝ→ℝ) (a b C : ℝ)
    (hC : 0≤C) (h : ∀ t∈Icc a b,HasDerivAt y (d t) t)
    (hbound : ∀ t∈Icc a b,|d t|≤C) :
    ∀ x∈Icc a b,∀ z∈Icc a b,|y x-y z|≤C*|x-z| := by
  have hforward : ∀ x∈Icc a b,∀ z∈Icc a b,x<z→|y z-y x|≤C*(z-x) := by
    intro x hx z hz hlt
    have hc : ContinuousOn y (Icc x z) := fun t ht=>(h t ⟨hx.1.trans ht.1,ht.2.trans hz.2⟩).continuousAt.continuousWithinAt
    have hd : DifferentiableOn ℝ y (Ioo x z) := fun t ht=>
      (h t ⟨hx.1.trans ht.1.le,ht.2.le.trans hz.2⟩).differentiableAt.differentiableWithinAt
    obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope y hlt hc hd
    rw [(h t ⟨hx.1.trans ht.1.le,ht.2.le.trans hz.2⟩).deriv] at he
    have hv := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp he
    have hb := hbound t ⟨hx.1.trans ht.1.le,ht.2.le.trans hz.2⟩
    rw [←hv,abs_mul,abs_of_pos (sub_pos.mpr hlt)]
    exact mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hlt.le)
  intro x hx z hz
  rcases lt_trichotomy x z with hlt | he | hgt
  · rw [abs_sub_comm (y x),abs_sub_comm x,abs_of_pos (sub_pos.mpr hlt)]
    exact hforward x hx z hz hlt
  · simp [he]
  · rw [abs_of_pos (sub_pos.mpr hgt)]
    exact hforward z hz x hx hgt

/-- Uniform radial velocity bound from bounded right hand side and fixed
    endpoint values. The proof uses the actual radial flux and a single
    mean-value point, so no regularity of the iterates is assumed. -/
theorem scalar_radial_velocity_bound (y v R : ℝ→ℝ) (m : ℕ) (a b B₀ B₁ D : ℝ)
    (ha : 0<a) (hab : a<b) (hD : 0≤D)
    (hy0 : y a=B₀) (hy1 : y b=B₁)
    (h : ∀ t∈Icc a b,HasDerivAt y (v t) t ∧
      HasDerivAt v (R t-(m:ℝ)/t*v t) t)
    (hR : ∀ t∈Icc a b,|R t|≤D) :
    ∀ t∈Icc a b,|v t|≤((b^m)*(|B₁-B₀|/(b-a)+D*(b-a)))/(a^m) := by
  have hb : 0<b := ha.trans hab
  have hc : ContinuousOn y (Icc a b) := fun t ht=>(h t ht).1.continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ y (Ioo a b) := fun t ht=>(h t (Ioo_subset_Icc_self ht)).1.differentiableAt.differentiableWithinAt
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope y hab hc hd
  rw [(h s (Ioo_subset_Icc_self hs)).1.deriv,hy0,hy1] at he
  let P := fun t=>t^m*v t
  let W := fun t=>t^m*R t
  have hP : ∀ t∈Icc a b,HasDerivAt P (W t) t := fun t ht=>
    scalar_radial_flux_jet v R m t (ha.trans_le ht.1) (h t ht).2
  have hW : ∀ t∈Icc a b,|W t|≤b^m*D := by
    intro t ht
    unfold W
    rw [abs_mul,abs_of_nonneg (pow_nonneg (ha.le.trans ht.1) _)]
    exact mul_le_mul (pow_le_pow_left₀ (ha.le.trans ht.1) ht.2 _) (hR t ht) (abs_nonneg _) (pow_nonneg hb.le _)
  intro t ht
  have hh := scalar_deriv_abs_bound P W a b (b^m*D) (by positivity) hP hW t ht s (Ioo_subset_Icc_self hs)
  have hts : |t-s|≤b-a := by rw [abs_le]; constructor <;> linarith [ht.1,ht.2,hs.1,hs.2]
  have hdiff := hh.trans (mul_le_mul_of_nonneg_left hts (by positivity))
  have hsV : |P s|≤b^m*(|B₁-B₀|/(b-a)) := by
    unfold P
    rw [he,abs_mul,abs_of_pos (pow_pos (ha.trans hs.1) _),abs_div,abs_of_pos (sub_pos.mpr hab)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha.le.trans hs.1.le) hs.2.le _) (by positivity)
  have hPbound : |P t|≤b^m*(|B₁-B₀|/(b-a)+D*(b-a)) := by
    have h := abs_add_le (P t-P s) (P s)
    rw [sub_add_cancel] at h
    linarith [hdiff,hsV]
  unfold P at hPbound
  rw [abs_mul,abs_of_pos (pow_pos (ha.trans_le ht.1) _)] at hPbound
  apply (le_div_iff₀ (pow_pos ha m)).mpr
  exact (by
    have hpow := pow_le_pow_left₀ ha.le ht.1 m
    nlinarith [mul_le_mul_of_nonneg_right hpow (abs_nonneg (v t))])

end Brezis.RadialEnergy

