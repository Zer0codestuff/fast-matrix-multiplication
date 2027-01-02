import NoncriticalAffineC1
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

noncomputable def koDensity (F : ℝ→ℝ) (t : ℝ) : ℝ := (Real.sqrt (F t))⁻¹
noncomputable def koTail (F : ℝ→ℝ) (t : ℝ) : ℝ := ∫ s in Ici t,koDensity F s
noncomputable def koCubicTail (F : ℝ→ℝ) (t : ℝ) : ℝ := ∫ s in Ici t,(koDensity F s)^3

theorem koDensity_nonneg (F : ℝ→ℝ) (t : ℝ) : 0≤koDensity F t :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem koDensity_pos (F : ℝ→ℝ) (t : ℝ) (h : 0<F t) : 0<koDensity F t :=
  inv_pos.mpr (Real.sqrt_pos.mpr h)

theorem koDensity_antitoneOn (F : ℝ→ℝ) (T : ℝ)
    (hF : MonotoneOn F (Ici T)) (hpos : ∀ t≥T,0<F t) :
    AntitoneOn (koDensity F) (Ici T) := by
  intro s hs t ht hst
  exact inv_anti₀ (Real.sqrt_pos.mpr (hpos s hs)) (Real.sqrt_le_sqrt (hF hs ht hst))

theorem koDensity_integrable_Ici (F : ℝ→ℝ) (T : ℝ)
    (h : IntegrableOn (koDensity F) (Ioi T) volume) :
    IntegrableOn (koDensity F) (Ici T) volume := (integrableOn_Ici_iff_integrableOn_Ioi (f:=koDensity F) (b:=T) (μ:=volume) (by finiteness)).mpr h

theorem koTail_nonneg (F : ℝ→ℝ) (t : ℝ) : 0≤koTail F t :=
  integral_nonneg (koDensity_nonneg F)

theorem koTail_tendsto_zero (F : ℝ→ℝ) : Tendsto (koTail F) atTop (𝓝 0) := by
  change Tendsto (fun t : ℝ=>∫ s in Ici t,koDensity F s) atTop (𝓝 0)
  simp_rw [integral_Ici_eq_integral_Ioi]
  exact tendsto_integral_Ioi_zero tendsto_id

theorem koDensity_integral_le_tail (F : ℝ→ℝ) (T a b : ℝ) (hT : T≤a)
    (h : IntegrableOn (koDensity F) (Ici T) volume) :
    (∫ x in Icc a b,koDensity F x)≤koTail F a := by
  exact setIntegral_mono_set (h.mono_set (Ici_subset_Ici.mpr hT))
    (ae_of_all _ (koDensity_nonneg F)) (Filter.Eventually.of_forall Icc_subset_Ici_self)

/-- Keller--Osserman and eventual monotonicity force the primitive to
    diverge. Finite intervals certify the contradiction without using
    an extended-real infinity cancellation. -/
theorem ko_primitive_tendsto (F : ℝ→ℝ) (T : ℝ)
    (hF : MonotoneOn F (Ici T)) (hpos : ∀ t≥T,0<F t)
    (hI : IntegrableOn (koDensity F) (Ici T) volume) : Tendsto F atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro B
  by_contra hn
  have hf := frequently_atTop.mp (not_eventually.mp hn)
  have hB : 0<B := by
    obtain ⟨t,ht,htB⟩ := hf T
    exact (hpos t ht).trans (lt_of_not_ge htB)
  have hbound : ∀ s≥T,F s≤B := by
    intro s hs
    obtain ⟨t,ht,htB⟩ := hf s
    exact (hF hs (hs.trans ht) ht).trans (le_of_not_ge htB)
  let a := (Real.sqrt B)⁻¹
  have ha : 0<a := inv_pos.mpr (Real.sqrt_pos.mpr hB)
  let b := T+(koTail F T+1)/a
  have hb : T≤b := by
    dsimp [b]
    linarith [div_nonneg (by linarith [koTail_nonneg F T] : 0≤koTail F T+1) ha.le]
  have hlow : ∀ x∈Icc T b,a≤koDensity F x := by
    intro x hx
    dsimp [a,koDensity]
    exact inv_anti₀ (Real.sqrt_pos.mpr (hpos x hx.1)) (Real.sqrt_le_sqrt (hbound x hx.1))
  have hi : IntegrableOn (koDensity F) (Icc T b) volume := hI.mono_set Icc_subset_Ici_self
  haveI : IsFiniteMeasure (volume.restrict (Icc T b)) := isFiniteMeasure_restrict.mpr (isCompact_Icc.measure_lt_top).ne
  have h := setIntegral_mono_on (integrable_const a) hi measurableSet_Icc hlow
  rw [setIntegral_const,smul_eq_mul,Measure.real_def,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hb)] at h
  have htail := koDensity_integral_le_tail F T T b le_rfl hI
  have he : (b-T)*a=koTail F T+1 := by dsimp [b]; field_simp [ha.ne']; ring
  linarith

theorem koCubic_integrable (F : ℝ→ℝ) (T : ℝ)
    (hF : MonotoneOn F (Ici T)) (hpos : ∀ t≥T,0<F t)
    (hc : Continuous F)
    (hI : IntegrableOn (koDensity F) (Ici T) volume) :
    IntegrableOn (fun t=>(koDensity F t)^3) (Ici T) volume := by
  have hM : Measurable (koDensity F) := by unfold koDensity; fun_prop
  apply (hI.const_mul ((koDensity F T)^2)).mono
    (hM.pow_const 3).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  have hX := koDensity_nonneg F x
  have hT := koDensity_nonneg F T
  have h := koDensity_antitoneOn F T hF hpos (show T∈Ici T from mem_Ici.mpr le_rfl) hx hx
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hX _),Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) hX)]
  have hh := (sq_le_sq₀ hX hT).mpr h
  nlinarith [mul_le_mul_of_nonneg_right hh hX]

theorem koCubicTail_nonneg (F : ℝ→ℝ) (t : ℝ) : 0≤koCubicTail F t :=
  integral_nonneg (fun _=>pow_nonneg (koDensity_nonneg _ _) _)

theorem koCubicTail_antitone (F : ℝ→ℝ) (T : ℝ)
    (hI : IntegrableOn (fun t=>(koDensity F t)^3) (Ici T) volume) :
    AntitoneOn (koCubicTail F) (Ici T) := by
  intro a ha b hb hab
  exact setIntegral_mono_set (hI.mono_set (Ici_subset_Ici.mpr ha))
    (ae_of_all _ (fun _=>pow_nonneg (koDensity_nonneg _ _) _))
    (Filter.Eventually.of_forall (Ici_subset_Ici.mpr hab))

theorem koCubicTail_vs_tail (F : ℝ→ℝ) (T a : ℝ) (ha : T≤a)
    (hF : MonotoneOn F (Ici T)) (hpos : ∀ t≥T,0<F t)
    (hI : IntegrableOn (koDensity F) (Ici T) volume)
    (hI3 : IntegrableOn (fun t=>(koDensity F t)^3) (Ici T) volume) :
    koCubicTail F a≤(koDensity F a)^2*koTail F a := by
  unfold koCubicTail koTail
  rw [←integral_const_mul]
  apply setIntegral_mono_on (hI3.mono_set (Ici_subset_Ici.mpr ha))
    ((hI.mono_set (Ici_subset_Ici.mpr ha)).const_mul _) measurableSet_Ici
  intro x hx
  have h := koDensity_antitoneOn F T hF hpos ha (ha.trans hx) hx
  have hh := (sq_le_sq₀ (koDensity_nonneg F x) (koDensity_nonneg F a)).mpr h
  nlinarith [mul_le_mul_of_nonneg_right hh (koDensity_nonneg F x)]

end Brezis.RadialEnergy

