import RelativeTail
import Dyadic

open MeasureTheory Set Finset Filter Function
open scoped BigOperators Topology
namespace Brezis.Dyadic

open BoxIntegral
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

noncomputable def boxMean (I : Box ι) (b : (ι → ℝ) → E) : E :=
  (mass I)⁻¹ • (∫ x in I, b x)

/-- The actual norm of the Bochner box mean is bounded by the average norm. -/
theorem box_mean_bound (I : Box ι) (b : (ι → ℝ) → E) (a : ℝ)
    (h : (∫ x in I, ‖b x‖) ≤ a*mass I) : ‖boxMean I b‖ ≤ a := by
  have hm := mass_pos I
  unfold boxMean
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hm.le]
  calc
    _ ≤ (mass I)⁻¹*(∫ x in I, ‖b x‖) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hm.le)
    _ ≤ (mass I)⁻¹*(a*mass I) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hm.le)
    _ = _ := by field_simp [hm.ne']

/-- For a continuous field, a finite subdivision depth suffices: every box
    of these small widths that contains a tail point has large average norm.
    This avoids the Lebesgue differentiation theorem in the stopping argument. -/
theorem small_box_average (I : Box ι) (b : (ι → ℝ) → E) (t : ℝ)
    (ht : 0 < t) (hcont : ContinuousOn b (Box.Icc I)) :
    ∃ k : ℕ, ∀ J ≤ I, (∀ i, J.upper i-J.lower i ≤ (I.upper i-I.lower i)/(2:ℝ)^k) →
      (∃ x ∈ J, t < ‖b x‖) → t/2*mass J ≤ ∫ x in J, ‖b x‖ := by
  have huc := I.isCompact_Icc.uniformContinuousOn_of_continuous hcont
  obtain ⟨d, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp huc (t/2) (by positivity)
  have he : ∀ i, ∀ᶠ k : ℕ in atTop, (I.upper i-I.lower i)/(2:ℝ)^k < d := by
    intro i
    have hl : Tendsto (fun k : ℕ => (I.upper i-I.lower i)/(2:ℝ)^k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    exact hl.eventually (Iio_mem_nhds hd)
  obtain ⟨k, hk⟩ := (Filter.eventually_all.mpr he).exists
  refine ⟨k, ?_⟩
  intro J hJI hw ⟨x, hx, hxt⟩
  have hJcc : Box.Icc J ⊆ Box.Icc I := Box.le_iff_Icc.mp hJI
  have hJint : IntegrableOn (fun y => ‖b y‖) J volume :=
    ((hcont.mono hJcc).norm.integrableOn_compact J.isCompact_Icc).mono_set Box.coe_subset_Icc
  have hc : IntegrableOn (fun _ : (ι → ℝ) => t/2) J volume := by
    let _ : IsFiniteMeasure (volume.restrict (J : Set (ι → ℝ))) :=
      isFiniteMeasure_restrict.mpr (J.measure_coe_lt_top volume).ne
    exact integrable_const _
  have hs : ∀ y ∈ J, t/2 ≤ ‖b y‖ := by
    intro y hy
    have hdist : dist x y < d := by
      apply (dist_pi_lt_iff hd).2
      intro i
      have hx' : x i ∈ Set.Ioc (J.lower i) (J.upper i) := hx i
      have hy' : y i ∈ Set.Ioc (J.lower i) (J.upper i) := hy i
      have hwidth := (hw i).trans_lt (hk i)
      rw [Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith [hx'.1, hy'.2], by linarith [hy'.1, hx'.2]⟩
    have hb := hu x (hJcc (Box.coe_subset_Icc hx)) y (hJcc (Box.coe_subset_Icc hy)) hdist
    have htriangle : ‖b x‖ ≤ dist (b x) (b y) + ‖b y‖ := by
      simpa [dist_zero_right] using dist_triangle (b x) (b y) 0
    linarith
  have hh := setIntegral_mono_on hc hJint J.measurableSet_coe hs
  rw [setIntegral_const] at hh
  simpa [mass, smul_eq_mul, mul_comm] using hh

/-- This is the scale-relative quadratic tail estimate used in equation (8),
    for the actual Euclidean-coordinate boxes. The BMO hypothesis is the
    exact variance bound on every subbox; no pointwise gradient estimate is assumed. -/
theorem box_relative_tail (I : Box ι) (b : (ι → ℝ) → E) (t D : ℝ)
    (ht : 0 < t) (hD : 0 ≤ D) (hcont : ContinuousOn b (Box.Icc I)) (hmeas : Measurable b)
    (hpar : (∫ x in I, ‖b x‖) ≤ (t/(4*(2:ℝ)^(Fintype.card ι)))*mass I)
    (hvar : ∀ J ≤ I, (∫ x in J, ‖b x-boxMean J b‖^2) ≤ D*mass J) :
    (∫ x in (I : Set (ι → ℝ)) ∩ {x | t < ‖b x‖}, ‖b x‖^2) ≤
      (16/9:ℝ)*D*((t/(4*(2:ℝ)^(Fintype.card ι)))^2)⁻¹*(∫ x in I, ‖b x‖^2) := by
  classical
  let ell : ℝ := t/(4*(2:ℝ)^(Fintype.card ι))
  have hell : 0 < ell := by dsimp [ell]; positivity
  have hcap : ell < t/2 := by
    dsimp [ell]
    have hp : (1:ℝ) ≤ 2^(Fintype.card ι) := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith
  let C := (16/9:ℝ)*D*(ell^2)⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let T : Set (ι → ℝ) := {x | t < ‖b x‖}
  have hTm : MeasurableSet T := measurableSet_lt measurable_const hmeas.norm
  let f : (ι → ℝ) → ℝ := T.indicator (fun x => ‖b x‖^2)
  have hb : ∀ J ≤ I, IntegrableOn (fun x => ‖b x‖) J volume := by
    intro J hj
    exact ((hcont.mono (Box.le_iff_Icc.mp hj)).norm.integrableOn_compact J.isCompact_Icc).mono_set Box.coe_subset_Icc
  have hbs : ∀ J ≤ I, IntegrableOn (fun x => ‖b x‖^2) J volume := by
    intro J hj
    exact ((hcont.mono (Box.le_iff_Icc.mp hj)).norm.pow 2 |>.integrableOn_compact J.isCompact_Icc).mono_set Box.coe_subset_Icc
  have hbc : ∀ J ≤ I, IntegrableOn (fun x => ‖b x-boxMean J b‖^2) J volume := by
    intro J hj
    exact (((hcont.mono (Box.le_iff_Icc.mp hj)).sub continuousOn_const).norm.pow 2 |>.integrableOn_compact J.isCompact_Icc).mono_set Box.coe_subset_Icc
  have hfi : ∀ J ≤ I, IntegrableOn f J volume := by
    intro J hj
    exact (hbs J hj).indicator hTm
  have hE : ∀ J : Box ι, (∫ x in J, f x) = ∫ x in (J : Set (ι → ℝ)) ∩ T, ‖b x‖^2 := by
    intro J
    change (∫ x in J, T.indicator (fun x => ‖b x‖^2) x) = _
    rw [integral_indicator hTm, Measure.restrict_restrict hTm, Set.inter_comm]
  let P := fun J : Box ι => (∫ x in J, ‖b x‖) ≤ ell*mass J
  obtain ⟨k, hsmall⟩ := small_box_average I b t ht hcont
  have hstop : ∀ J ≤ I, P J → ∀ s, ¬ P (J.splitCenterBox s) →
      (∫ x in J.splitCenterBox s, f x) ≤ C*(∫ x in J.splitCenterBox s, ‖b x‖^2) := by
    intro J hJI hP s hbad
    let K := J.splitCenterBox s
    have hKI : K ≤ I := (J.splitCenterBox_le s).trans hJI
    have hma : (∫ x in K, ‖b x‖) ≤ t/4*mass K := by
      have hch := child_average_bound J s b ell (hb J hJI) hP
      have heq : (2:ℝ)^(Fintype.card ι)*ell = t/4 := by
        dsimp [ell]
        field_simp
      simpa only [heq] using hch
    have hm := box_mean_bound K b (t/4) hma
    have hmass := stopping_mass_bound volume (K : Set (ι → ℝ)) b ell hell
      (K.measure_coe_lt_top volume).ne (hb K hKI) (hbs K hKI) (le_of_lt (lt_of_not_ge hbad))
    rw [hE K]
    calc
      _ ≤ (16/9:ℝ)*(∫ x in K, ‖b x-boxMean K b‖^2) :=
        cell_tail_energy volume (K : Set (ι → ℝ)) b (boxMean K b) t K.measurableSet_coe hTm hm (hbs K hKI) (hbc K hKI)
      _ ≤ (16/9:ℝ)*(D*mass K) := mul_le_mul_of_nonneg_left (hvar K hKI) (by norm_num)
      _ ≤ (16/9:ℝ)*(D*((ell^2)⁻¹*(∫ x in K, ‖b x‖^2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass hD) (by norm_num)
      _ = _ := by dsimp [C]; ring
  have hleaf : ∀ J ≤ I, (∀ i, J.upper i-J.lower i ≤ (I.upper i-I.lower i)/(2:ℝ)^k) →
      P J → (∫ x in J, f x) ≤ C*(∫ x in J, ‖b x‖^2) := by
    intro J hJI hw hp
    have noT : ∀ x ∈ J, x ∉ T := by
      intro x hx hxt
      have ha := hsmall J hJI hw ⟨x,hx,hxt⟩
      have hm := mass_pos J
      dsimp [P] at hp
      nlinarith
    have hzero : (∫ x in J, f x) = 0 := by
      rw [hE J]
      have he : (J : Set (ι → ℝ)) ∩ T = ∅ := by
        exact Set.eq_empty_iff_forall_notMem.2 (fun x hx => noT x hx.1 hx.2)
      rw [he, setIntegral_empty]
    rw [hzero]
    exact mul_nonneg hC (integral_nonneg (fun _ => sq_nonneg _))
  have hfinal := finite_dyadic_stopping I k P (fun J => ∫ x in J, f x)
    (fun J => ∫ x in J, ‖b x‖^2) C
    (fun J hj => integral_split J f (hfi J hj))
    (fun J hj => integral_split J _ (hbs J hj)) hstop hleaf hpar
  rw [hE I] at hfinal
  exact hfinal

end Brezis.Dyadic
